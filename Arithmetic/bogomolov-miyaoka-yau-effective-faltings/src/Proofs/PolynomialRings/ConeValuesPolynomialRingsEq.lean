import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Arithmetic2.V.EffectiveForm

section Values
variable {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F)

private lemma ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ArtinGaloisDefsNs6.val, h]

private lemma ArtinGaloisDefsNs6.tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact map_one z.φ

private lemma ArtinGaloisDefsNs6.artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hy), ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z hx, ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z hy, ← map_mul]; rfl

private lemma ArtinGaloisDefsNs6.polynomial_rings_mem_of_mvpoly_poly_lem_264 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z (hw i)
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_240 {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section ConvexMeasureNs2232

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private lemma mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma mvpoly_poly_inj_le_lem_8 {σ : Type} [DecidableEq σ] (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma abs_le_lem_1440 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma polynomial_rings_le_of_abs_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (polynomial_rings_le_of_abs_lem_4 hG k b).trans ((Nat.le_succ _).trans (abs_le_lem_1440 hG _))

private lemma polynomial_rings_le_lem_1910 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (polynomial_rings_le_of_abs_lem_4 hG j b)

end ConvexMeasureNs2232

namespace CoreArithmeticNs2252
variable {n : ℕ} (X : CoreArithmeticNs2252 n)

private def artinGaloisDef_576 : ArtinGaloisNs758 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_96 {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma polynomial_rings_eq_lem_2282 {G : ℕ → ℕ} (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (l : Fin n) : AlgOfSize (G 1) X.τ (X.τ l) := by
  have h0 : AlgOfSize 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, mvpoly_poly_inj_le_lem_8 _, by simp⟩
  exact (h_mem_hyp_2498 X.artinGaloisDef_576 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : ArtinGaloisDefsNs6 X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma polynomial_rings_ne_zero_lem_32 (hG : CoreArithmeticNs3170 G) (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hgen : X.ArtinGaloisNs1996 z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : AlgOfSize g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : AlgOfSize (G g) X.τ x⁻¹ := (h_mem_hyp_2498 X.artinGaloisDef_576 g x x hx hx).2.2.2.1
  have hxA := hgen x (artin_galois_prop_lem_3028 (((Nat.le_succ g).trans (abs_le_lem_1440 hG g)).trans hg) hx)
  have h_step_hyp_3272 := hgen _ (artin_galois_prop_lem_3028 hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← ArtinGaloisDefsNs6.artin_galois_mem_lem_24 z hxA h_step_hyp_3272, mul_inv_cancel₀ hx0, ArtinGaloisDefsNs6.tensor_liouville_eq_zero_lem_2]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_42 (hG : CoreArithmeticNs3170 G) (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (hgen : X.ArtinGaloisNs1996 z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, AlgOfSize g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : Bounded2 g p) (coeff_ne_zero_of_val_lem : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : QuotOfSize g w (aeval w p) := ⟨p, 1, hp, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩
  have hx : AlgOfSize (G g) X.τ (aeval w p) := (hR X.artinGaloisDef_576 g ι).1 w _ hw hq
  exact (X.polynomial_rings_ne_zero_lem_32 z hG h_mem_hyp_2498 hgen hg coeff_ne_zero_of_val_lem hx).1

end CoreArithmeticNs2252

theorem PolynomialRingsPolyNs2 : IsCoreArithmeticEqPred1970 := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, core_arithmetic_le_of_exp_norm_lem⟩ := hL
  obtain ⟨h_mem_hyp_2498, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (polynomial_rings_le_lem_1910 hG hk s).trans (core_arithmetic_le_of_exp_norm_lem s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, AlgOfSize s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (artin_galois_prop_lem_3028 ((Nat.le_succ s).trans ((abs_le_lem_1440 hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩
    have hτ : ∀ l, AlgOfSize (G (s + 1)) X.τ (X.τ l) := fun l =>
      artin_galois_prop_lem_3028 (hG.1 (by omega)) (X.polynomial_rings_eq_lem_2282 h_mem_hyp_2498 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (abs_le_lem_1440 hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (abs_le_lem_1440 hG _))
    have h_step_hyp_21340 : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (artin_galois_prop_lem_3028 ((show G (s + 1) ≤ G (G (G (s + 1))) from polynomial_rings_le_of_abs_lem_4 hG 2 _).trans hg) (hτ l))
    apply X.polynomial_rings_ne_zero_of_mvpoly_poly_lem_42 z hG h_mem_hyp_2498 hR hgen hg X.τ hτ H (witt_subspace_prop_of_mvpoly_poly_lem_190 hgs h_step_hyp_60686) (X.polynomial_rings_ne_zero_of_mvpoly_poly_lem_96 h_ne_zero_hyp_280)
    rw [(ArtinGaloisDefsNs6.polynomial_rings_mem_of_mvpoly_poly_lem_264 z X.τ h_step_hyp_21340 H).2]
    exact h_step_hyp_24646
  · exact fun x hx0 hx => X.polynomial_rings_ne_zero_lem_32 z hG h_mem_hyp_2498 hgen h1 hx0 hx
  · intro ι _ w hw
    have h_step_hyp_3576 : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(ArtinGaloisDefsNs6.polynomial_rings_mem_of_mvpoly_poly_lem_264 z w h_step_hyp_3576 p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra coeff_ne_zero_of_val_lem
      exact X.polynomial_rings_ne_zero_of_mvpoly_poly_lem_42 z hG h_mem_hyp_2498 hR hgen h2 w hw p hp coeff_ne_zero_of_val_lem ((ArtinGaloisDefsNs6.polynomial_rings_mem_of_mvpoly_poly_lem_264 z w h_step_hyp_3576 p).2.trans hz)
    · obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ :=
        (hQ X.artinGaloisDef_576 s ι w x ⟨(show Fintype.card X.artinGaloisDef_576.τ = n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : QuotOfSize (G s) w x)
      have hwG : ∀ i, AlgOfSize (G s) X.τ (w i) := fun i =>
        artin_galois_prop_lem_3028 ((Nat.le_succ s).trans (abs_le_lem_1440 hG s)) (hw i)
      have hbv := X.polynomial_rings_ne_zero_of_mvpoly_poly_lem_42 z hG h_mem_hyp_2498 hR hgen h3 w hwG b hb polynomial_rings_eq_lem_496
      obtain ⟨h_mvpoly_poly_mem_hyp_4, h_step_hyp_47270⟩ := ArtinGaloisDefsNs6.polynomial_rings_mem_of_mvpoly_poly_lem_264 z w h_step_hyp_3576 b
      obtain ⟨-, h_step_hyp_19406⟩ := ArtinGaloisDefsNs6.polynomial_rings_mem_of_mvpoly_poly_lem_264 z w h_step_hyp_3576 a
      have zmodDef_48 : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← ArtinGaloisDefsNs6.artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← h_step_hyp_19406, ← h_step_hyp_47270, eq_div_iff hbv, mul_comm, zmodDef_48]
      rw [hxv]
      exact div_mem (polynomial_rings_mem_of_mvpoly_poly_lem_240 _ a) (polynomial_rings_mem_of_mvpoly_poly_lem_240 _ b)

end Arithmetic2.MilnorWood.Cone
