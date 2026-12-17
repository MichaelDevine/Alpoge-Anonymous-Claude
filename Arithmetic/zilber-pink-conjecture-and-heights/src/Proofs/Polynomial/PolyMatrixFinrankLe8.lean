import Proofs.Matrix.MatrixDetTraceLe15
import Proofs.Polynomial.PolyMatrixSubmoduleLe8
import Proofs.Finrank.FinrankMod10
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank17

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Top.AuxNs6326
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_4804 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
theorem aux_le_lem_1150 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) {E : AuxStruct54} (z : aux_sym_4729.AuxNs4961.aux_sym_1601 E aux_sym_6930) {q : ℕ} (_ : q ≤ aux_sym_6930) (aux_sym_3555 : aux_sym_4729.AuxNs5415.finsetCardDef_20 E q) {N₀ : ℕ}
    (_ : N₀ ≤ aux_sym_4729.A 80 aux_sym_6930) : ∀ y (A B G H : aux_sym_5898 E.n) X,
    (∀ U ∈ [A, B, G, H], E.aux_sym_5787 U y ∧ ∃ N ≤ X + N₀, E.AuxNs313 U N) → E.aux_sym_5787 ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ aux_sym_4729.A 95 aux_sym_6930, E.AuxNs313 ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := aux_sym_3555
  obtain ⟨a, _, ha⟩ := aux_sym_4836 E aux_sym_6930 aux_sym_8675 z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ aux_sym_4729.A 95 aux_sym_6930 := fun X => by repeat' first | exact aux_sym_4729.AuxNs4685.aux_le_lem_56 aux_sym_8675 | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_151 ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.up ‹_›) | exact aux_sym_4729.AuxNs4685.aux_decl_38 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4685.aux_sym_4055 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_sym_7848 aux_sym_8675 | apply aux_sym_4729.AuxNs4685.aux_decl_331 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], AuxNs4273 (U.map (aux_sym_5088 γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (aux_sym_463.aux_le_lem_4688 (h1 P hP).1 _ _ N r (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1 (aux_sym_122.aux_lem_17073 g d)).1 (by gcongr)
  have aux_sym_1850 : ∀ x, (aux_sym_5088 γ⁻¹).mulVecLin ((aux_sym_5088 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (aux_eq_lem_10532 (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (aux_decl_213 (aux_decl_213 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective aux_sym_1850)] at s'
  obtain ⟨N, nb, aux_sym_9054⟩ := (ha _ _ s').1 _ (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1
  have := aux_sym_122.aux_lem_17073 (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 aux_sym_9054
  rw [← Submodule.map_comp, show (aux_sym_5088 γ⁻¹).mulVecLin ∘ₗ (aux_sym_5088 γ).mulVecLin = LinearMap.id from LinearMap.ext aux_sym_1850,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem aux_lem_6476 {n : ℕ} : AuxNs4273 (⊤ : aux_sym_5898 n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [aux_sym_7755, Pi.single_apply] <;> split_ifs <;> simp
theorem aux_le_lem_5869 {n n' : ℕ} {a : aux_sym_3583 n ℤ} {a' : aux_sym_3583 n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |aux_sym_5035 a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (aux_sym_2758 n n').surjective i <;> rw [aux_eq_lem_15578]
  exacts [h i, h' i]
theorem aux_lem_22712 {n X Y : ℕ} {D D' : AuxStruct54} {U : aux_sym_5898 n} (f : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 D.n ℚ × aux_sym_3583 D'.n ℚ) (h : AuxNs4273 U X) (k : ∀ a : aux_sym_3583 n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : aux_sym_3583 D.n ℤ) (b' : aux_sym_3583 D'.n ℤ), d ≠ 0 ∧ d • f (aux_sym_7755 a) = (aux_sym_7755 b, aux_sym_7755 b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    AuxNs4273 (aux_decl_188 (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (aux_sym_294 h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, aux_sym_5035 b b', (aux_eq_lem_15698 b b').symm, aux_le_lem_5869 v v'⟩
theorem aux_eq_zero_lem_1020 {n : ℕ} : aux_sym_7755 (0 : aux_sym_3583 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem aux_sym_162 {R : ℕ} {D D' : AuxStruct54} (s : aux_sym_4729.aux_sym_2788 D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : aux_sym_4729.AuxNs4330 R α) {T : aux_sym_5898 D'.n} (t : AuxNs4273 T (aux_sym_4729.A 9 R)) :
    AuxNs4273 (aux_decl_188 α.mulVecLin.graph) (aux_sym_4729.A 40 R) ∧ AuxNs4273 (aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod T)) (aux_sym_4729.A 40 R) ∧
      AuxNs4273 (aux_decl_188 ((D.aux_sym_5619 (LinearMap.ker α.mulVecLin)).prod (⊥ : aux_sym_5898 D'.n))) (aux_sym_4729.A 40 R) := by
  have aux_sym_8675 := s.1
  choose β aux_sym_8407 aux_sym_6691 using fun i j => aux_sym_4729.AuxNs4685.aux_sym_713 (q i j)
  have aux_sym_1305 : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : aux_sym_3583 D.n ℚ) i, x ⬝ᵥ aux_sym_7755 (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, aux_sym_7755, aux_sym_8407, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := aux_sym_4836 D R aux_sym_8675 (aux_sym_4729.AuxNs4685.aux_lem_13301 s)
  obtain ⟨c, _, hc⟩ := aux_lem_2913 aux_sym_8675 s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨aux_lem_22712 _ aux_lem_6476 fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, aux_sym_1305, ?_, fun i => ?_, fun i =>
    (aux_sym_2926 l (aux_sym_6691 i)).trans (Int.ofNat_le.2 (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))⟩, aux_lem_22712 _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, aux_eq_zero_lem_1020]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (aux_sym_4729.AuxNs4961.up le_rfl))⟩, aux_lem_22712 _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 aux_sym_6691,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : aux_sym_5898 D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, aux_eq_zero_lem_1020]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [aux_sym_7755]) (funext fun i => (e (aux_sym_7755 x) i).symm.trans (by simp [aux_sym_7755, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, aux_sym_1305, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem aux_lem_1570 (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_1716 : aux_sym_4729.AuxNs4685.auxDef_2683) (pd : aux_sym_4729.AuxNs4685.auxDef_566) : aux_sym_4729.AuxNs4685.auxDef_1608 := fun D D' α z R s s' sα sz aux_sym_4565 aux_sym_3555 => by
  have h_step_34083 := aux_sym_1716 D' R z s.1 s'.2.1.1 sz aux_sym_4565.aux_sym_5619.2
  have aux_sym_1028 : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, aux_sym_4565.lie, mulVec_mulVec]
  have aux_sym_4812 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.aux_decl_364 z := aux_lem_33201.1 (aux_iff_lem_1676.2 fun _ => And.right)
  have aux_sym_1303 : ∀ t ∈ D'.aux_decl_364 z, ∀ t' ∈ D'.aux_decl_364 z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    aux_sym_4565.aux_sym_5619.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.aux_decl_364 z ≤ D'.aux_sym_5619 (LinearMap.range α.mulVecLin) := sInf_le ⟨aux_lem_24617, aux_mem_lem_1715 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← eq_of_matrix_lem_481, mulVec_mulVec, aux_sym_4565.aux_sym_5619.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.aux_decl_364 z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => aux_iff_lem_1823.1 (l a) _ ⟨x, rfl⟩
  generalize D'.aux_decl_364 z = T at aux_sym_4812 aux_sym_1303 cm h_step_34083
  have aux_sym_6691 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, cm x t' b, aux_sym_1303 t a t' b, aux_eq_lem_10312 t, cm x' t a, aux_sym_1028, neg_zero, add_zero,
      add_zero, add_zero]
  have aux_sym_4184 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (aux_sym_4062 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← eq_of_matrix_linear_map_lem_13]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have h_step_42480 : ∀ y ∈ D.X, D.aux_sym_7570 (D.aux_sym_5619 K) y := fun y h => ⟨h, aux_lem_24617, aux_mem_lem_1715 fun x hx => aux_sym_4565.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 α.mulVecLin.graph) (aux_sym_5035 y (aux_sym_4062 α *ᵥ y + z)) ∧
      (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod T)) (aux_sym_5035 y (aux_sym_4062 α *ᵥ y + z)) ∧
      (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 ((D.aux_sym_5619 K).prod (⊥ : aux_sym_5898 D'.n))) (aux_sym_5035 y (aux_sym_4062 α *ᵥ y + z)) := fun y h => by
    have h' := aux_sym_4565.mem y h
    refine ⟨aux_lem_16072 h h' (fun p a q b => ?_) fun q b φ => ?_, prod_lem_87 (aux_sym_122.aux_lem_18342 h) (aux_iff_lem_1782.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), prod_lem_87 (aux_lem_4423 (h_step_42480 y h)) (aux_sym_122.aux_lem_18342 h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (aux_sym_1028 _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, aux_sym_4184]; simpa only [add_zero, mulVecLin_apply] using aux_sym_6691 (φ ∘ y) q.1 _ (aux_sym_4812 φ) 0 T.zero_mem
    · rw [aux_sym_1303 t a t' b]; exact zero_mem _
    · rw [aux_sym_4184, aux_sym_5935, add_mulVec, cm _ t a, aux_sym_1303 _ (aux_sym_4812 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := no _ (mem_connectedComponentIn D.mem)
  have sp := pd D D' R s s'
  have aux_sym_8675 := sp.1
  obtain ⟨a, _, ha⟩ := aux_sym_4836 _ _ aux_sym_8675 (aux_sym_4729.AuxNs4685.aux_lem_13301 sp)
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_sym_162 s sα h_step_34083
  have : aux_sym_4729.A 40 R ≤ aux_sym_4729.A 39 (aux_sym_4729.A 1 R) := (aux_sym_4729.AuxNs4961.aux_eq_lem_6854 (j := 39) (k := 1)).ge
  have u : (aux_sym_4729.A 40 R + 2) ^ a ≤ aux_sym_4729.A 50 (aux_sym_4729.A 1 R) := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  obtain ⟨aux_sym_10678, aux_sym_8407, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, h_step_27774, d2⟩ := (ha _ _ t2).1 _ aux_sym_6544
  obtain ⟨aux_sym_5246, aux_sym_5404, d3⟩ := (ha _ _ aux_sym_9222).1 _ aux_sym_1186
  have hk := aux_le_lem_1150 aux_sym_8675 lv aux_sym_6849 (aux_sym_4729.AuxNs4685.aux_lem_13301 sp) (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl) aux_sym_3555 (aux_sym_4729.AuxNs4961.up (aux_sym_4729.AuxNs4961.ad aux_sym_8675 (aux_sym_4729.AuxNs4961.ad aux_sym_8675 (aux_sym_8407.trans u) (h_step_27774.trans u)) (aux_sym_4729.AuxNs4961.up (aux_sym_5404.trans u))))
  clear aux_sym_8407 h_step_27774 aux_sym_5404 u ha
  refine ⟨_, (aux_sym_4729.AuxNs4961.aux_eq_lem_6854 (j := 95) (k := 1)).le.trans (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := no y h
  let U := D.aux_sym_5619 K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact aux_sym_6691 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_step_6638 : D.aux_sym_7570 U y := ⟨h, fun x hx x' hx' => ⟨aux_lem_24617 x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 (h_step_42480 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (aux_sym_4184 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (aux_lem_33201.1 a1.2.2 φ)) (Submodule.mem_sup_right (aux_sym_4812 φ))⟩⟩
  have e : (aux_decl_188 α.mulVecLin.graph ⊔ aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod V) ⊔ aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod T)) ⊓ aux_decl_188 ((D.aux_sym_5619 K).prod ⊥) =
      aux_decl_188 (U.prod ⊥) := by
    rw [eq_of_submodule_lem_17, eq_of_submodule_lem_17, eq_of_submodule_lem_57]
    refine congrArg aux_decl_188 (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := prod_lem_87 (aux_lem_4423 h_step_6638) (aux_sym_122.aux_lem_18342 a1.1)
  rw [← e] at o
  obtain ⟨N, nb, aux_sym_9054⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, aux_sym_10678, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨prod_lem_87 (aux_sym_122.aux_lem_18342 h) (aux_lem_4423 a1), N', by omega, aux_lem_10948 d⟩, List.forall_mem_cons.2 ⟨⟨aux_sym_6544, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨aux_sym_1186, aux_sym_5246, by omega, d3⟩⟩⟩⟩) o
  rw [e] at aux_sym_9054
  refine ⟨N, ⟨U, h_step_6638, fun x hx x' hx' => ?_, aux_lem_10846 aux_sym_9054⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.aux_decl_364 (aux_sym_4062 α *ᵥ y + z) ≤ (D.aux_decl_364 y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (aux_lem_32166 h).2.1 m hm m' hm', (aux_sym_6691 m m' t ht t' ht').symm⟩,
    aux_lem_33201.2 fun φ => aux_sym_4184 φ y ▸ Submodule.add_mem_sup ⟨_, aux_lem_33201.1 (aux_lem_32166 h).2.2 φ, rfl⟩ (aux_sym_4812 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (aux_lem_24617 x hx.1 x' hx'.1) ((sInf_le (h_step_42480 y h).2 : D.aux_decl_364 y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine aux_sym_122.aux_sym_5360 (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩ trivial fun v _ => ?_
  rw [trace_eq_lem_82]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 w, neg_eq_zero]
  refine aux_iff_lem_1823.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [aux_sym_1028, aux_eq_lem_10312 w, mulVec_neg, aux_sym_1028, f, cm _ t ht, neg_zero, mulVec_zero]
end aux_sym_6671.Top.AuxNs6326
namespace aux_sym_6671.Top.AuxNs833
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
theorem aux_lem_30798 : aux_sym_4729.AuxNs4685.auxDef_12343 := fun pd aux_sym_7266 dg F S g nm aux_sym_4837 re aux_sym_6827 D R s => by
  obtain ⟨D', α, z, U, aux_sym_4565, aux_sym_10991, sα, sz, im⟩ := aux_sym_4837 D R s
  obtain ⟨a, a1, ha⟩ := aux_sym_6827 D' U _ aux_sym_10991
  have s' := aux_sym_10991.2.2.choose_spec.1.1
  have l := aux_sym_4729.AuxNs4685.aux_sym_10656 g
  replace s := aux_sym_4729.AuxNs4685.aux_lem_30134 s (l R)
  replace sz : aux_sym_4729.auxDef_6426 ℝ (F R) z := fun j => sz j.1
  have sp := aux_sym_4729.AuxNs4685.aux_lem_30134 (pd D D' _ s s') ((aux_sym_4729.AuxNs4961.up le_rfl).trans (g.le _))
  replace s := aux_sym_4729.AuxNs4685.aux_lem_30134 s (l _)
  replace s' := aux_sym_4729.AuxNs4685.aux_lem_30134 s' (l _)
  replace sz := aux_sym_4729.AuxNs4685.aux_lem_25768 sz (l _)
  replace sα := aux_sym_4729.AuxNs4685.aux_lem_33514 sα (l _)
  have aux_sym_2187 : aux_sym_4729.AuxNs34 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have aux_sym_8675 : aux_sym_4729.aux_sym_6058 (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ aux_sym_8675 (nm.nm D 3 _ s aux_sym_2187).r (nm.nm D' 3 _ s' aux_sym_2187).r (nm.nm D' 3 _ s' aux_sym_2187).ζ aux_sym_4565.mem
    (nm.aux_sym_8744 D D' α z 3 3 _ s s' aux_sym_2187 aux_sym_2187 sα sz ⟨aux_sym_4565.lie, aux_sym_4565.aux_sym_5619, aux_sym_4565.mem⟩)
  obtain ⟨c, _, hc⟩ := aux_sym_7266 D D' α z _ (aux_sym_4729.AuxNs4685.aux_lem_30134 s (l _)) (aux_sym_4729.AuxNs4685.aux_lem_30134 s' (l _)) (aux_sym_4729.AuxNs4685.aux_lem_33514 sα (l _)) (aux_sym_4729.AuxNs4685.aux_lem_25768 sz (l _)) aux_sym_4565 (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : aux_sym_4729.A 20 (F (F (F R))) ≤ aux_sym_4729.A 20 (F (F (F R))) := le_rfl
  have o : ((aux_sym_4729.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ aux_sym_4729.aux_sym_8270 F R := aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 3) (show _ ≤ aux_sym_4729.A 120 (F (F (F R))) from by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  generalize aux_sym_4729.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have aux_sym_3389 : (0 : ℝ) ≤ b := b.cast_nonneg
  have aux_sym_5270 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end aux_sym_6671.Top.AuxNs833
namespace aux_sym_6671.Top.AuxNs5526
open Module Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6501
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
theorem aux_lem_8853 {D D' : AuxStruct54} {α} (h : D.Hom D' α) : aux_sym_4729.aux_sym_3340 D D' α 0 :=
  have l : D'.aux_decl_364 0 ≤ ⊥ := sInf_le ⟨(aux_sym_122.aux_lem_18342 (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [aux_eq_zero_lem_1359, Matrix.zero_mul], aux_iff_lem_443.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem aux_lem_19375 {n R : ℕ} (b : aux_sym_4729.aux_sym_6058 R) : aux_sym_4729.auxDef_6426 ℝ R (0 : aux_sym_3583 n ℝ) := fun _ => aux_sym_4729.AuxNs924.aux_sym_738 (le_trans (by decide) b)
theorem aux_lem_1673 : aux_sym_4729.AuxNs4685.auxDef_1613 := by
  intro dg F S g nm D D' α R s s' q h
  have aux_sym_2187 : aux_sym_4729.AuxNs34 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have aux_sym_8675 : aux_sym_4729.aux_sym_6058 (F R) := s.1.trans (aux_sym_4729.AuxNs4685.aux_sym_10656 g _)
  have hc := dg D D' _ _ α 0 _ aux_sym_8675 (nm.nm D 3 _ s aux_sym_2187).r (nm.nm D' 3 _ s' aux_sym_2187).r (nm.nm D' 3 _ s' aux_sym_2187).ζ (aux_lem_8853 h).mem
    (nm.aux_sym_8744 D D' α 0 3 3 _ s s' aux_sym_2187 aux_sym_2187 q (aux_lem_19375 s.1) (aux_lem_8853 h))
  have o : aux_sym_4729.A 20 (F R) + 1 ≤ aux_sym_4729.aux_sym_8270 F R := aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 1) (aux_sym_4729.AuxNs4961.ad aux_sym_8675 (j := 20) le_rfl (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (a := 1) (by decide)))
  generalize aux_sym_4729.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, aux_sym_10146, -, s, s0, aux_sym_10046⟩ := hc y k η a b
  rw [add_zero] at aux_sym_10146 aux_sym_10046
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), aux_sym_10146, by positivity, s, s0, fun i => ⟨(aux_sym_10046 i).1, (aux_sym_10046 i).2.1,
    fun σ => ((aux_sym_10046 i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem aux_lem_4905 : aux_sym_4729.AuxNs4685.auxDef_5578 := fun cl F S g nm D R s c₀ => by
  have aux_sym_2187 : aux_sym_4729.AuxNs34 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.aux_sym_8744 D D 1 0 3 3 _ s s aux_sym_2187 aux_sym_2187 (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using aux_sym_4729.AuxNs924.aux_lem_17504 (K := ℚ) (c := 1) (by simpa) p, aux_sym_4729.AuxNs924.aux_sym_738 p]) (aux_lem_19375 s.1)
    (aux_lem_8853 ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : aux_sym_5046 D.n ℚ).map _ = 1 from aux_eq_lem_4667, one_mulVec]⟩)
  simp only [aux_eq_lem_4667, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (aux_sym_4729.AuxNs4685.aux_sym_10656 g _)) (nm.nm D 3 _ s aux_sym_2187).r this c₀).imp fun _ h =>
    ⟨fun P m => aux_sym_4729.AuxNs924.aux_sym_2248 (h.1 P m) (aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 1) le_rfl), h.2⟩
end aux_sym_6671.Top.AuxNs5526
