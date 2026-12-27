//! Codegen identities for functions, coroutine polls and compiler drop shims.
use super::*;
use rustc_abi::{TagEncoding, Variants};
use rustc_middle::mono::MonoItem;

fn frame<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> Option<Json> {
    let id = instance.def_id();
    if !id.is_local() || !tcx.is_coroutine(id) || !matches!(instance.def, ty::InstanceKind::Item(_))
    {
        return None;
    }
    let frame = Ty::new_coroutine(tcx, id, instance.args);
    let layout = tcx
        .layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(frame))
        .ok()?;
    let Variants::Multiple {
        tag,
        tag_encoding: TagEncoding::Direct,
        tag_field,
        variants,
    } = &layout.variants
    else {
        return None;
    };
    let offsets = variants
        .iter()
        .map(|v| {
            Json::Arr(
                v.field_offsets
                    .iter()
                    .map(|i| Json::Uint(i.bytes().into()))
                    .collect(),
            )
        })
        .collect();
    Some(Json::obj(vec![
        (
            "tag",
            Json::Uint(layout.fields.offset(tag_field.index()).bytes().into()),
        ),
        ("tag_bytes", Json::Uint(tag.size(&tcx).bytes().into())),
        ("size", Json::Uint(layout.size.bytes().into())),
        ("variants", Json::Arr(offsets)),
    ]))
}

pub(super) fn capture(tcx: TyCtxt<'_>) -> Json {
    if env::var_os("CPP_CONTRACTS_RUST_EVENTS").is_none() {
        return Json::Null;
    }
    let mut records = BTreeMap::new();
    for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
        for item in unit.items().keys() {
            let MonoItem::Fn(instance) = *item else {
                continue;
            };
            let id = instance.def_id();
            let key = tcx.symbol_name(instance).name.to_string();
            let row = Json::obj(vec![
                ("unit", Json::Str(unit.name().to_string())),
                ("instance", Json::Str(instance.to_string())),
                ("def_hash", Json::Str(tcx.def_path_hash(id).0.to_string())),
                ("frame", frame(tcx, instance).unwrap_or(Json::Null)),
            ]);
            if records.insert(key.clone(), row).is_some() {
                records.insert(key, Json::Null);
            }
        }
    }
    Json::obj(vec![
        ("symbols", Json::Obj(records)),
        (
            "cpu",
            Json::Str(
                tcx.sess
                    .opts
                    .cg
                    .target_cpu
                    .clone()
                    .unwrap_or_else(|| tcx.sess.target.cpu.to_string()),
            ),
        ),
        (
            "features",
            Json::Str(tcx.sess.opts.cg.target_feature.clone()),
        ),
        (
            "target_layout",
            Json::Str(tcx.sess.target.data_layout.to_string()),
        ),
    ])
}
