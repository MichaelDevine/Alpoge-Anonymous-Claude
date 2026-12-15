import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone.PolynomialRingsNs548
open MvPolynomial Arithmetic2.V.EffectiveForm

variable {n : ℕ}

private abbrev artinGaloisDef_576 (X : CoreArithmeticNs2252 n) : ArtinGaloisNs758 := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P := (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have := (combinatorics_graph_eq_lem_6106 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem mvpoly_poly_le_lem_90 {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hR : Bounded2 g' R) : Bounded2 (g + g') (P * R) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem mvpoly_poly_prop_lem_302 {σ : Type} (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 i) k

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hB, hz⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (h_step_hyp_17684 : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : CoreArithmeticNs2252 n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, AlgOfSize g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded2 g P) :
    AlgOfSize (G g) X.τ (aeval w P) :=
  (h_step_hyp_17684.2.1 (artinGaloisDef_576 X) g ι).1 w (aeval w P) hw ⟨P, 1, hP, mvpoly_poly_eq_lem_34 g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem witt_subspace_prop_lem_806 {G : ℕ → ℕ} (h_step_hyp_17684 : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : CoreArithmeticNs2252 n} {g : ℕ} {a : X.K}
    (ha : AlgOfSize g X.τ a) : AlgOfSize (G g) X.τ a⁻¹ :=
  (h_step_hyp_17684.1 (artinGaloisDef_576 X) g a a ha ha).2.2.2.1

private theorem submodule_le_lem_2 (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem artin_galois_prop_lem_2916 {G : ℕ → ℕ} (h_step_hyp_17684 : PolynomialRingsNs10.CoreArithmeticNs134 G) {Q : System} {X : CoreArithmeticNs2252 n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, AlgOfSize s X.τ (x p)) (p : Fin Q.N) :
    AlgOfSize (G s) X.τ (Q.pow x p) := by
  rw [submodule_le_lem_2]
  refine artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_17684 x hx ?_
  split_ifs
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 ((Nat.div_le_self _ _).trans hW) (mvpoly_poly_prop_lem_302 p _)
  · exact mvpoly_poly_le_lem_90 s

theorem polynomial_rings_prop_lem_556 {G : ℕ → ℕ} (h_step_hyp_17684 : PolynomialRingsNs10.CoreArithmeticNs134 G) {Q : System} {X : CoreArithmeticNs2252 n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, AlgOfSize s X.τ (x p))
    (ha : AlgOfSize s X.τ a) (p : Fin Q.N) (e : ℕ) :
    AlgOfSize (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, AlgOfSize (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact artin_galois_prop_lem_3028 (by omega) ha
    · exact artin_galois_prop_lem_3028 (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_17684 w hw (witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (g := Q.W) ?_ (mvpoly_poly_prop_lem_302 none e)))
  · omega
  · split_ifs
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.div_le_self _ _) (mvpoly_poly_prop_lem_302 _ _)
    · exact mvpoly_poly_le_lem_90 _

private theorem polynomial_rings_eq_zero_lem_448 {Q : System} (hL : Q.CoreArithmeticNs134) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def IsMvpolyPolyLePred60 (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem polynomial_rings_eq_lem_2920 (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (IsMvpolyPolyLePred60 Q p) = Q.tensorLiouvilleDef_6 a⁻¹ z p := by
  unfold IsMvpolyPolyLePred60 System.tensorLiouvilleDef_6
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem polynomial_rings_prop_lem_604 {Q : System} (hL : Q.CoreArithmeticNs134) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    Bounded2 (1 + s) (IsMvpolyPolyLePred60 Q p) := by
  have hp := polynomial_rings_eq_zero_lem_448 hL p
  unfold IsMvpolyPolyLePred60
  refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) ?_
  split_ifs
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_prop_lem_302 _ _)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_prop_lem_302 _ _)

theorem polynomial_rings_prop_lem_812 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_17684 : PolynomialRingsNs10.CoreArithmeticNs134 G) {Q : System} {X : CoreArithmeticNs2252 n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.CoreArithmeticNs134) (hQ : Q.PolynomialRingsNs10 s) (hz : ∀ p, AlgOfSize s X.τ (z p))
    (ha : AlgOfSize s X.τ a) :
    (∀ p, AlgOfSize (G^[4] s) X.τ (Q.tensorLiouvilleDef_6 a⁻¹ z p)) ∧
      ∀ S l, AlgOfSize (G^[4] s) X.τ (aeval (Q.tensorLiouvilleDef_6 a⁻¹ z) (Q.δ S l))⁻¹ := by
  have ideal_mem_lem_130 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := ideal_mem_lem_130 s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, AlgOfSize (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact artin_galois_prop_lem_3028 (by omega) (hz q)
    · exact witt_subspace_prop_lem_806 h_step_hyp_17684 ha
    · exact artin_galois_prop_lem_3028 (by omega) ha
  have mvpoly_poly_ideal_exists_lem_42 : ∀ b, b ≤ G b := fun b => by have := ideal_mem_lem_130 b; omega
  have complex_analytic_lt_lem_12 : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact mvpoly_poly_ideal_exists_lem_42 _
  have h_le_hyp_12202 : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ complex_analytic_lt_lem_12; rw [Function.iterate_succ_apply' G 2]; exact mvpoly_poly_ideal_exists_lem_42 _
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ p, AlgOfSize (G^[2] s) X.τ (Q.tensorLiouvilleDef_6 a⁻¹ z p) := fun p => by
    rw [← polynomial_rings_eq_lem_2920]
    exact artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_17684 w hw (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_lem_604 hL hW p))
  refine ⟨fun p => artin_galois_prop_lem_3028 h_le_hyp_12202 (nat_deg_eq_of_mvpoly_poly_lem_12 p), fun S l => ?_⟩
  have hB : Bounded2 (s + s * (1 + s)) (aeval (IsMvpolyPolyLePred60 Q) (Q.δ S l)) :=
    combinatorics_graph_prop_of_mvpoly_poly_lem_82 ((hQ.2 l).2 S).2 _ (polynomial_rings_prop_lem_604 hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have zmodDef_48 : aeval (Q.tensorLiouvilleDef_6 a⁻¹ z) (Q.δ S l) = aeval w (aeval (IsMvpolyPolyLePred60 Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (IsMvpolyPolyLePred60 Q i)) = Q.tensorLiouvilleDef_6 a⁻¹ z from funext (polynomial_rings_eq_lem_2920 Q z a)]
  rw [zmodDef_48]
  exact artin_galois_prop_lem_3028 complex_analytic_lt_lem_12 (witt_subspace_prop_lem_806 h_step_hyp_17684 (artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_17684 w hw (witt_subspace_prop_of_mvpoly_poly_lem_190 hle hB)))

end Arithmetic2.MilnorWood.Cone.PolynomialRingsNs548
