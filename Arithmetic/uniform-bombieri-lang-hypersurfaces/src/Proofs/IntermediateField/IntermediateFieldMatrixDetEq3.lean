import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203.AuxNs1424
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* aux_sym_5292 W := IsLocalRing.residue W
theorem aux_lem_29783 (h : a ∈ W) : aux_sym_4713 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem aux_eq_zero_lem_629 (h : a ∉ W) : aux_sym_4713 W a = 0 := dif_neg h
theorem aux_lem_12473 : aux_sym_4713 W 0 = 0 := (aux_lem_29783 (zero_mem W)).trans (map_zero (ρ W))
theorem aux_eq_lem_8509 : aux_sym_4713 W 1 = 1 := (aux_lem_29783 (one_mem W)).trans (map_one (ρ W))
theorem aux_eq_lem_9732 (ha : a ∈ W) (hb : b ∈ W) : aux_sym_4713 W (a + b) = aux_sym_4713 W a + aux_sym_4713 W b := by
  rw [aux_lem_29783 ha, aux_lem_29783 hb, aux_lem_29783 (add_mem ha hb), ← map_add]; rfl
theorem aux_eq_lem_5745 (ha : a ∈ W) (hb : b ∈ W) : aux_sym_4713 W (a - b) = aux_sym_4713 W a - aux_sym_4713 W b := by
  rw [aux_lem_29783 ha, aux_lem_29783 hb, aux_lem_29783 (sub_mem ha hb), ← map_sub]; rfl
theorem aux_eq_lem_8291 (ha : a ∈ W) (hb : b ∈ W) : aux_sym_4713 W (a * b) = aux_sym_4713 W a * aux_sym_4713 W b := by
  rw [aux_lem_29783 ha, aux_lem_29783 hb, aux_lem_29783 (mul_mem ha hb), ← map_mul]; rfl
theorem aux_eq_lem_10324 (ha : a ∈ W) (n : ℕ) : aux_sym_4713 W (a ^ n) = aux_sym_4713 W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, aux_eq_lem_8509]
  | succ n ih => rw [pow_succ, pow_succ, aux_eq_lem_8291 (pow_mem ha n) ha, ih]
theorem aux_eq_lem_12946 (n : ℕ) : aux_sym_4713 W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, aux_lem_12473]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, aux_eq_lem_9732 (natCast_mem W n) (one_mem W), ih, aux_eq_lem_8509]
theorem sum_eq_lem_433 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : aux_sym_4713 W (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_4713 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_lem_12473
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, aux_eq_lem_9732 (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem prod_eq_lem_56 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : aux_sym_4713 W (∏ i ∈ s, f i) = ∏ i ∈ s, aux_sym_4713 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_eq_lem_8509
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, aux_eq_lem_8291 (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem aux_lem_27184 (x : aux_sym_5292 W) : ∃ a ∈ W, aux_sym_4713 W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (aux_lem_29783 y.2).trans e⟩
theorem aux_iff_lem_1340 (h : a ∈ W) : aux_sym_4713 W a = 0 ↔ W.valuation a < 1 := by
  rw [aux_lem_29783 h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem aux_mem_lem_1476 (h : aux_sym_4713 W a ≠ 0) : a ∈ W := by_contra fun n => h (aux_eq_zero_lem_629 n)
theorem aux_eq_lem_4817 (h : aux_sym_4713 W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (aux_mem_lem_1476 h)).eq_of_not_lt (mt (aux_iff_lem_1340 (aux_mem_lem_1476 h)).2 h)
theorem aux_ne_zero_lem_319 (h : aux_sym_4713 W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ aux_lem_12473)
theorem aux_mem_lem_711 (h : aux_sym_4713 W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, aux_eq_lem_4817 h, inv_one])
theorem aux_sym_303 (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : aux_sym_4713 W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := aux_sym_4713 W a⁻¹) (by rw [← aux_eq_lem_8291 h i, mul_inv_cancel₀ z, aux_eq_lem_8509])
theorem aux_eq_lem_12961 (h : aux_sym_4713 W a ≠ 0) : aux_sym_4713 W a⁻¹ = (aux_sym_4713 W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← aux_eq_lem_8291 (aux_mem_lem_1476 h) (aux_mem_lem_711 h), mul_inv_cancel₀ (aux_ne_zero_lem_319 h), aux_eq_lem_8509])
theorem det_eq_of_matrix_lem_46 [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : aux_sym_4713 W M.det = (M.map (aux_sym_4713 W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, aux_lem_29783 M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (aux_lem_29783 (h i j)).symm))
theorem aux_decl_209 (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, aux_sym_4713 W a = 0 → aux_sym_4713 W' (T a) = 0) :
    ∃ T' : aux_sym_5292 W →+ aux_sym_5292 W', ∀ a ∈ W, T' (aux_sym_4713 W a) = aux_sym_4713 W' (T a) := by
  choose s s1 s2 using aux_lem_27184 (W := W)
  have k : ∀ a ∈ W, aux_sym_4713 W' (T (s (aux_sym_4713 W a))) = aux_sym_4713 W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← aux_eq_lem_5745 (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [aux_eq_lem_5745 (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => aux_sym_4713 W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [aux_eq_lem_9732 (s1 x) (s1 y), s2, s2, map_add, aux_eq_lem_9732 (h _ (s1 x)) (h _ (s1 y))] at this
theorem exists_of_ring_hom_comap_lem_2 (α : K →+* K') (h : W'.comap α = W) : ∃ β, aux_sym_1872 W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := aux_decl_209 (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    aux_sym_303 (fun y => aux_ne_zero_lem_319 n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact aux_mem_lem_711 n)) z
  replace k : ∀ a ∈ W, T (aux_sym_4713 W a) = aux_sym_4713 W' (α a) := k
  have aux_sym_5336 : T 1 = 1 := by rw [← aux_eq_lem_8509, k _ (one_mem W), map_one, aux_eq_lem_8509]
  have aux_sym_5555 : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := aux_lem_27184 x
    obtain ⟨y, hy, rfl⟩ := aux_lem_27184 y
    rw [← aux_eq_lem_8291 hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, aux_eq_lem_8291 ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, aux_sym_5336⟩, aux_sym_5555⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [aux_eq_zero_lem_629 ha, aux_eq_zero_lem_629 (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : aux_sym_9773 W W'] {g : K'}
theorem alg_hom_eq_lem_127 (a : K) : algebraMap (aux_sym_5292 W) (aux_sym_5292 W') (aux_sym_4713 W a) = aux_sym_4713 W' (algebraMap K K' a) := o.aux_sym_2756.2 a
theorem aux_lem_29707 : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.aux_sym_2756.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (aux_lem_29707.2 h) k
theorem aux_eq_lem_14947 (h : a ∈ W) (k : g ∈ W') : aux_sym_4713 W' (a • g) = aux_sym_4713 W a • aux_sym_4713 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, alg_hom_eq_lem_127, aux_eq_lem_8291 (aux_lem_29707.2 h) k]
theorem mem_of_submodule_lem_3 {U : Submodule K K'} (h : g ∈ U) : aux_sym_4713 W' g ∈ aux_sym_2528 W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem aux_le_lem_2151 {U U' : Submodule K K'} (h : U ≤ U') : aux_sym_2528 W W' U ≤ aux_sym_2528 W W' U' := Submodule.span_mono (Set.image_mono h)
theorem aux_eq_lem_9487 : aux_sym_2528 W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := aux_lem_27184 x; e ▸ mem_of_submodule_lem_3 trivial
variable (g : ι → K') (li : LinearIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem aux_mem_lem_1365 (i : ι) : g i ∈ W' := aux_mem_lem_1476 (li.ne_zero i)
theorem sum_eq_lem_562 (h : ∀ i ∈ s, c i ∈ W) : aux_sym_4713 W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, aux_sym_4713 W (c i) • aux_sym_4713 W' (g i) := by
  rw [sum_eq_lem_433 _ _ fun i m => smul_mem' (h i m) (aux_mem_lem_1365 g li i)]
  exact Finset.sum_congr rfl fun i m => aux_eq_lem_14947 (h i m) (aux_mem_lem_1365 g li i)
theorem aux_sym_168 : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ aux_sym_4713 W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ aux_sym_4713 W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [sum_eq_lem_562 g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => aux_sym_4713 W (c i / c j)) e j m
  rw [div_self z, aux_eq_lem_8509] at this
  exact one_ne_zero this
theorem aux_sym_271 (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := aux_sym_168 g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (aux_mem_lem_711 u)
    rw [e, mul_inv_cancel_right₀ (aux_ne_zero_lem_319 u)] at this
    exact aux_lem_29707.1 this
end
theorem aux_sym_8097 {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [aux_sym_9773 W W'] [aux_sym_9773 W' W'']
    [aux_sym_9773 W W''] (h : IsScalarTower K K' K'') : IsScalarTower (aux_sym_5292 W) (aux_sym_5292 W') (aux_sym_5292 W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := aux_lem_27184 x
  rw [alg_hom_eq_lem_127, alg_hom_eq_lem_127, alg_hom_eq_lem_127, ← IsScalarTower.algebraMap_apply]
theorem eventually_ne_zero_lem_12 {𝒲 : aux_sym_7879 𝕜} (r : aux_sym_22 𝒲) [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in aux_sym_8188, aux_sym_4713 (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => aux_sym_303 z h.1 h.2
theorem aux_lem_17346 : aux_sym_7723 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end AuxNs5267.aux_sym_9203.AuxNs1424
