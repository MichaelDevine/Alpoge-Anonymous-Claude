module
public import Proofs.ArtinGalois.CurvesTableMatrixSum28
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

namespace ArtinGaloisBoundsNs8

section h_step_hyp_25860

variable {R F : Type} [Field R] [Field F] (z : CoreArithmeticNs62 R F)

private theorem polynomial_rings_eq_lem_4206 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem artin_galois_mem_lem_24 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem artin_galois_mem_lem_14 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem prod_mem_lem_158 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, tensor_liouville_eq_zero_lem_2 z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, core_arithmetic_eq_lem_15176⟩ := ih h'
    have matrix_eq_lem_2288 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem matrix_eq_lem_2288 hA, by rw [artin_galois_mem_lem_24 z matrix_eq_lem_2288 hA, core_arithmetic_eq_lem_15176]⟩

private theorem polynomial_rings_mem_of_matrix_det_lem {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, artin_galois_eq_zero_lem_6])
  have h1 := artin_galois_mem_lem_24 z ha hinv
  rw [mul_inv_cancel₀ ha0, tensor_liouville_eq_zero_lem_2] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end h_step_hyp_25860

section Bounds

variable {G : ℕ → ℕ}

private theorem artin_galois_le_lem_938 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem artin_galois_le_lem_452 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact artin_galois_le_lem_938 hG _)

private theorem artin_galois_le_lem_158 (hG : CoreArithmeticNs3170 G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem witt_subspace_le_lem_470 (hG : CoreArithmeticNs3170 G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := artin_galois_le_lem_452 hG b
  have h := artin_galois_le_lem_158 hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem artin_galois_prop_lem_2054 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private theorem artin_galois_nonempty_lem_16 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K}
    {ι : Type} [DecidableEq ι] (schemes_curves_eq_lem_3492 : LinIndepStruct14) (hK : MatrixLinearNs232 k K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) :
    Nonempty (ArtinGaloisDefsNs P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, diff_deriv_eq_lem_12⟩ := schemes_curves_eq_lem_3492 k K P.L hK
  choose D h_step_hyp_3686 h_step_hyp_13630 using fun j => diff_deriv_eq_lem_12 (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, prop_fld_2092 := h_step_hyp_3686
           prop_fld_666 := fun j f => by simp [h_step_hyp_13630] }⟩

end ArtinGaloisBoundsNs8

open ArtinGaloisBoundsNs8 in
theorem artin_galois_eq_lem_614 : ArtinGaloisBoundsNs8 := by
  intro InfPlacePrimeCardStruct h_step_hyp_21922 h_step_hyp_54214 h_step_hyp_23084 h_step_hyp_33864 h_step_hyp_12392 h_eq_hyp_5400 h_step_hyp_19676 hPow h_step_hyp_14894 h_step_hyp_38680 h_step_hyp_15928 h_eq_hyp_44 h_step_hyp_60378 h_computable_hyp_72 h_step_hyp_58122 h_step_hyp_10462 h_step_hyp_5028
    h_step_hyp_30316 h_step_hyp_4398 G G' h_step_hyp_58680 h_step_hyp_46302 h_step_hyp_44832 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := h_step_hyp_58680.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := h_step_hyp_23084 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (combinatorics_graph_le_lem_1586 hG (by norm_num : 1 ≤ 99) b).trans (h_step_hyp_58680.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Corollaries.log_height_le_lem_88 _).trans
    hS.height_le
  have val_fld_4718 : G (G g) ≤ G' g := (combinatorics_graph_le_lem_1586 hG (by norm_num : 2 ≤ 99) g).trans (h_step_hyp_58680.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => artin_galois_prop_lem_2054 (hrep f hf) val_fld_4718
    (mul_le_mul_of_nonneg_right (by exact_mod_cast val_fld_4718) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have polynomial_rings_le_lem_1402 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have h_diff_hyp_96 : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (polynomial_rings_le_lem_1402 j) _) (h_diff_hyp_96 j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.polynomial_rings_mem_of_has_deriv_deriv_lem 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)
  obtain ⟨z', hz'⟩ := h_step_hyp_38680 F K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, zmodDef_48⟩ := h_step_hyp_54214 F K 𝓑 q M x P z P' z' h_step_hyp_14894 (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := h_step_hyp_21922 P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := artin_galois_nonempty_lem_16 (𝓑 := 𝓑) h_step_hyp_15928 hS.polynomial_rings_mem_of_has_deriv_deriv_lem P'
  obtain ⟨𝒪⟩ := h_eq_hyp_44 F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := h_step_hyp_12392 F K 𝓑 M P' Y e
  obtain ⟨Φ₀, h_step_hyp_60184⟩ := h_step_hyp_12392 F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, IsCardProdExistsPred10 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, core_arithmetic_eq_lem_15176⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = value_2 (x i₀) _ at core_arithmetic_eq_lem_15176
    rw [AlgHom.commutes, (hz'.const c).2] at core_arithmetic_eq_lem_15176
    rw [Function.iterate_zero, id, ← core_arithmetic_eq_lem_15176] at h
    simpa using h
  have h_step_hyp_9356 : ∀ e' : ℕ, deriv_eq_lem_12 P' e' ∈ z'.A ∧
      z'.val (deriv_eq_lem_12 P' e') = ∏ j, ((e' : F) - value_2 (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.WittSubspaceNs16), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - value_2 (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, core_arithmetic_eq_lem_15176⟩ := hz'.mem (.inl j) 𝓑.t (polynomial_rings_le_lem_1402 j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [artin_galois_mem_lem_14 z' hc.1 hA, hc.2, core_arithmetic_eq_lem_15176]; rfl⟩
    obtain ⟨hA, core_arithmetic_eq_lem_15176⟩ := prod_mem_lem_158 z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [deriv_eq_lem_12, core_arithmetic_eq_lem_15176]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.WittSubspaceNs16, ∏ j, ((e' : F) - value_2 (q j) 𝓑.t) ≠ 0 := fun e' matrix_linear_eq_zero_lem_1192 =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' matrix_linear_eq_zero_lem_1192).symm
  have h_eq_hyp_4880 : ∀ e₁ ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ e₂ ≤ Fintype.card 𝓑.WittSubspaceNs16,
      deriv_eq_lem_12 P' e₁ / deriv_eq_lem_12 P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.WittSubspaceNs16 + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := h_step_hyp_9356 e₁
    obtain ⟨hA₂, hv₂⟩ := h_step_hyp_9356 e₂
    have h0 : z'.val (deriv_eq_lem_12 P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [artin_galois_mem_lem_24 z' hA₁ hinv, polynomial_rings_mem_of_matrix_det_lem z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.WittSubspaceNs16 →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' matrix_linear_eq_zero_lem_1192
    obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_45532⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = value_2 (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have h_abs_le_hyp_170 := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = value_2 (x i) 𝓑.t - e' := by
      rw [artin_galois_mem_lem_14 z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 coeff_ne_zero_of_val_lem
    have hinv := hz'.inv _ h_abs_le_hyp_170 h0
    rw [hS']
    exact ⟨hinv, by rw [polynomial_rings_mem_of_matrix_det_lem z' h_abs_le_hyp_170 h0 hinv, huv]; exact h_step_hyp_45532⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.WittSubspaceNs16 + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := h_step_hyp_33864 InfPlacePrimeCardStruct h_step_hyp_5028 F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have h_eq_hyp_8270 : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := h_eq_hyp_5400 InfPlacePrimeCardStruct h_step_hyp_5028 F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := h_eq_hyp_5400 InfPlacePrimeCardStruct h_step_hyp_5028 F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) h_step_hyp_60184 l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have h_integrable_hyp_158 : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have val_fld_5152 : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := witt_subspace_le_lem_470 hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (artin_galois_le_lem_938 hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := combinatorics_graph_le_lem_1586 hG (by norm_num) _
      _ ≤ G' (g + k) := h_step_hyp_58680.2 _
      _ ≤ D := hD
  have key := h_step_hyp_19676 G hG h_step_hyp_44832 h_step_hyp_4398 h_step_hyp_5028 h_step_hyp_30316 h_computable_hyp_72 h_step_hyp_58122 h_step_hyp_10462 F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' val_fld_5152 hL
    hcoeff h_eq_hyp_8270 (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (h_eq_hyp_4880 e he 0 (Nat.zero_le _)) (h_eq_hyp_4880 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← zmodDef_48]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := witt_subspace_le_lem_470 hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.WittSubspaceNs16)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((h_integrable_hyp_158.trans (by omega : g ≤ g + D)).trans (artin_galois_le_lem_938 hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (artin_galois_le_lem_938 hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := combinatorics_graph_le_lem_1586 hG (by norm_num) _
    _ ≤ G' (g + D) := h_step_hyp_58680.2 _

end Corollaries.Curves
