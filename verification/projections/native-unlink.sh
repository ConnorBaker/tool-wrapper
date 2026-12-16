mkdir -p "$out"
bash ${VERIFICATION}/projections/support/native-unlink.sh ${GLIBC_SOURCE} ${MUSL_SOURCE} ${RUST_SOURCE}/std/src ${VENDOR} "$out"
