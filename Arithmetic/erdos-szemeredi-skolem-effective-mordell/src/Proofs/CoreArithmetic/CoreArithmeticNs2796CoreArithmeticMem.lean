import Proofs.CoreArithmetic.ArtinGaloisNs790CoreArithmetic3952
import Proofs.CoreArithmetic.CoreArithmeticNs1034CoreArithmeticMem
import Proofs.PolynomialRings.TPolyTotDeg
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticEq
import Proofs.ArtinGalois.SchemesCurvesNs36AbsLeFin
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesNe
import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticEq

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}

theorem core_arithmetic_mem_lem_866 [NumberField K] (Y : Finset AlgebraicNumbers) :
    ∃ m, ∀ g : CoreArithmeticNs92 K, IsPrimeExistsPred200 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := abs_le_of_fin_place_lem_2 (N := (ArtinGaloisNs790.ConvexMeasureConeNs2 (Y : Set AlgebraicNumbers)).comap (CoreArithmeticNs92 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : ArtinGaloisNs2550 K => (core_arithmetic_eq_lem_4310 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : CoreArithmeticNs40 (ArtinGaloisNs2322.prime_eventually_lem (e.comp (algebraMap K AlgebraicNumbers))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).val_iff_lem_74 _).1 ((E.val_iff_lem_74 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem CoreArithmeticNs1276.IsAbsExistsPred156 (h : CoreArithmeticNs1276 A X π) (σ : CoreArithmeticNs92 K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := schemes_curves_ne_zero_lem_120 h a
  obtain ⟨a', e⟩ := h.combinatorics_graph_eq_lem_462 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem CoreArithmeticNs1276.IsCoreArithmeticEqPred2 (h : CoreArithmeticNs1276 A X π) {j : ℕ} {P : SchemesCurvesNs36.CoreArithmeticNs1034 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem CoreArithmeticNs1276.polynomial_rings_eq_zero_of_inj_lem_4 [NumberField K] [NumberField M] (h : CoreArithmeticNs1276 A X π) : ∃ m, ∀ σ : CoreArithmeticNs92 K, IsPrimeExistsPred200 m σ.1 →
    ∀ (j : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := ArtinGaloisNs790.CoreArithmeticNs1034.core_arithmetic_mem_lem_502 M
  obtain ⟨m₁, h₁⟩ := core_arithmetic_mem_lem_866 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.IsIntegralExistsPred.polynomial_rings_eq_zero_of_inj_lem_4
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.IsCoreArithmeticEqPred2 p
  let D : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine core_arithmetic_eq_zero_of_coprime_lem_4 π D hc d (core_arithmetic_exists_lem_780 (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.IsAbsExistsPred156 σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : CoreArithmeticNs92 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (core_arithmetic_prop_lem_3952 i (le_max_left ..)))⟩, rfl⟩
  have u := h.galois_mem_lem_4 γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ core_arithmetic_prop_lem_3952 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
