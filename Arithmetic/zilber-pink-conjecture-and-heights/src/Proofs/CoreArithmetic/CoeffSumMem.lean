import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.PolynomialRings.PolynomialRingsNs1194PolynomialRingsMvpoly

theorem PureShimuraBounds.J.coeff_sum_mem_lem_80 (lv : PureShimura.F.CanonicalHeights) {F : ℕ → ℕ} (h : PolynomialRingsNs1402.CardNcardAbsStruct2 F) : PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F := fun D R s => ⟨(h D R s).1, fun B b M m l p q =>
  let ⟨w, r, η, a, c, d, e⟩ := (h D R s).2 B b M m l p q
  ⟨w, r, η, a, c, ⟨d.1.2.2.2.1, PureShimuraBounds.PolynomialRingsNs1194.deriv_mem_lem_42 lv d.1⟩, e⟩⟩
