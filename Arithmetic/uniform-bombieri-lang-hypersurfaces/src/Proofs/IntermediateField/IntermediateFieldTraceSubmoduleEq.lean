import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs
import Proofs.IntermediateField.IntermediateFieldTraceSubmodule
set_option autoImplicit false
noncomputable section
namespace AuxNs5267.aux_sym_9203
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule Finset
namespace aux_sym_10149
open aux_sym_2504.aux_sym_10149
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* aux_sym_5292 W := IsLocalRing.residue W
theorem aux_lem_29783 (h : a ∈ W) : aux_sym_4713 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem aux_eq_lem_8291 (h : a ∈ W) (h' : b ∈ W) : aux_sym_4713 W (a * b) = aux_sym_4713 W a * aux_sym_4713 W b := by
  rw [aux_lem_29783 h, aux_lem_29783 h', aux_lem_29783 (mul_mem h h'), ← map_mul]; rfl
theorem aux_eq_lem_8509 : aux_sym_4713 W 1 = 1 := (aux_lem_29783 (one_mem W)).trans (map_one (ρ W))
theorem aux_eq_lem_10324 (h : a ∈ W) (n : ℕ) : aux_sym_4713 W (a ^ n) = aux_sym_4713 W a ^ n := by rw [aux_lem_29783 h, aux_lem_29783 (pow_mem h n), ← map_pow]; rfl
theorem sum_eq_lem_433 (h : ∀ i, f i ∈ W) : aux_sym_4713 W (∑ i, f i) = ∑ i, aux_sym_4713 W (f i) := by
  rw [sum_congr rfl fun i _ => aux_lem_29783 (h i), ← map_sum, aux_lem_29783 (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem prod_eq_lem_56 (h : ∀ i, f i ∈ W) : aux_sym_4713 W (∏ i, f i) = ∏ i, aux_sym_4713 W (f i) := by
  rw [prod_congr rfl fun i _ => aux_lem_29783 (h i), ← map_prod, aux_lem_29783 (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem aux_eq_lem_974 (x : aux_sym_5292 W) : ∃ a ∈ W, aux_sym_4713 W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (aux_lem_29783 a.2).trans e⟩
theorem aux_eq_lem_11735 (h : ∀ i, f i ∈ W) (N : ℕ) : aux_sym_4713 W '' AuxNs7 f N = AuxNs7 (aux_sym_4713 W ∘ f) N := by
  rw [AuxNs7, Set.image_image]
  exact Set.image_congr fun α _ => (prod_eq_lem_56 fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => aux_eq_lem_10324 (h i) _)
theorem aux_lem_2419 [Algebra 𝕜 L] [aux_sym_7723 𝕜 L] [Algebra 𝕜 K] (φ : K →ₐ[𝕜] L) (f : ι → K)
    (h : ∀ a, φ a ∈ IntermediateField.adjoin 𝕜 (Set.range (φ ∘ f))) : aux_sym_7723 𝕜 K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map 𝕜 _ φ).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (aux_sym_7723.reg (φ a) (g.algHom φ))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.commutes q).trans e)⟩ }
end aux_sym_10149
open aux_sym_10149 aux_sym_2504.aux_sym_10149
theorem aux_sym_281 (aux_sym_6199 : auxDef_10206 𝕜) (aux_sym_6815 : traceFinrankEventuallyDef 𝕜) : auxDef_7877 𝕜 := by
  intro W R L σ _ _ _ _ _ z D s G I H fr s0 aux_sym_6904 aux_sym_3413
  obtain ⟨K, _, _, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (_ : Algebra 𝕜 K) (_ : IsScalarTower 𝕜 K L)
      (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin 𝕜 (Set.range z) :=
    ⟨IntermediateField.adjoin 𝕜 (Set.range z), _, _, _, inferInstance, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := aux_lem_2419 (IsScalarTower.toAlgHom 𝕜 K L) y (hy ▸ hK :)
  have := aux_lem_2419 (Algebra.ofId 𝕜 L) (0 : σ → 𝕜) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := aux_decl_343 (k := K) (L := L)
  obtain ⟨U, fU, u1, aux_sym_8753, aux_sym_10939, u4⟩ : ∃ U : Submodule 𝕜 L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span 𝕜 (insert 1 (Set.range m ∪ Set.range m')), (aux_sym_6904.sup (fg_finset_sup I H fun r _ => aux_sym_3413 r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((Algebra.linearMap K L ∘ₗ
    Algebra.trace K L).restrictScalars 𝕜)) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q 𝕜 z (e * 3) * U).map (LinearMap.mulLeft 𝕜 (d⁻¹ ^ 3)), ((fg_span (aux_lem_6339 _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := aux_sym_6199 W R 𝕜 L
  unfold aux_sym_8606
  filter_upwards [a1, (aux_sym_6199 W R K L).1, (aux_sym_6815 W R K L).1 fd, a3 _ (aux_lem_6339 z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ aux_sym_8188 from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, aux_sym_10146, _⟩ aux_sym_8407 aux_sym_6691 wz aux_sym_10673 wd h_step_25643 hp o' C hC j r hr q g hg
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := @aux_sym_8407 o
  have : FiniteDimensional (aux_sym_5292 (W K p)) (aux_sym_5292 (W L p)) := Module.finite_of_finrank_pos (aux_sym_5404 ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (aux_sym_4713 (W L p) a)) = aux_sym_4713 _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.aux_sym_2756.1.ge (aux_sym_9087 a h).1, (congrArg o.β (aux_sym_9087 a h).2).trans (o.aux_sym_2756.2 _)⟩
  have aux_sym_9404 : ∀ {V : Submodule 𝕜 L} {x}, x ∈ V → aux_sym_4713 _ x ∈ aux_sym_2528 (W 𝕜 p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have aux_sym_1403 : ∀ {V : Submodule 𝕜 L}, V ≤ U → aux_sym_2528 (W 𝕜 p) (W L p) V ≤ aux_sym_2528 _ _ U := fun h => span_mono (Set.image_mono h)
  have := aux_sym_216 (τ := o.β.toAddMonoidHom.comp (Algebra.trace (aux_sym_5292 (W K p)) (aux_sym_5292 (W L p))).toAddMonoidHom) (d := aux_sym_4713 _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (trace_eq_of_prime_lem hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.aux_sym_2756.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := aux_sym_4713 _ ∘ m) (m' := aux_sym_4713 _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := aux_eq_lem_974 x
      have t := fun l => t0 _ (mul_mem (aux_sym_10673 l).1 h)
      refine ((congrArg _ (du x)).trans (sum_eq_lem_433 fun l => mul_mem (t l).1 (aux_sym_10673 l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [aux_eq_lem_8291 (t l).1 (aux_sym_10673 l).2, ← (t l).2, aux_eq_lem_8291 (aux_sym_10673 l).1 h]; rfl)
    (aux_eq_lem_8509 (W := W L p) ▸ aux_sym_9404 aux_sym_10939) (fun l => ⟨aux_sym_9404 (u4 l).1, aux_sym_9404 (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← aux_eq_lem_8291 w' w'', ← aux_eq_lem_8291 w (mul_mem w' w''), Q, ← aux_eq_lem_11735 wz, ← aux_sym_6691.1]
      have := aux_sym_9404 (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [aux_eq_lem_8291 wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (aux_sym_1403 u1) j) (aux_sym_1403 (aux_sym_8753 r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q 𝕜 z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← aux_eq_lem_11735 wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q 𝕜 z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact aux_eq_lem_8291 w w' ▸ aux_sym_9404 (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (aux_eq_lem_8291 (pow_mem h_step_25643 3) w).trans (by
    rw [v, aux_eq_lem_10324 h_step_25643, ← mul_assoc, ← mul_pow, ← aux_eq_lem_8291 h_step_25643 wd, inv_mul_cancel₀ d0, aux_eq_lem_8509, one_pow, one_mul])⟩
end AuxNs5267.aux_sym_9203
