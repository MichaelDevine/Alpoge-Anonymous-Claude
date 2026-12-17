import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyIff5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Complex.ComplexFinsetCardIff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix Finset Polynomial aux_sym_6671.L Module NumberField H IntermediateField
variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ}
theorem complex_finset_iff_lem_3 (k : ℕ) : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 k) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, aux_sym_4729.AuxNs4390.complex_iff_of_finset_card_lem k⟩
theorem complex_eq_lem_107 (wr : polyFinrankDef_3) (D : AuxStruct54) : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 D) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => ∀ 𝔱 x π, AuxNs6081 D 𝔱 x → aux_sym_1158 𝔱 π → ∃ h E, aux_sym_4159 D.L c h E ∧ E 0 = aux_sym_8633 ℂ π := by
  classical
  refine (complex_finset_iff_lem_3 (D.n + 1)).aux_lem_508 fun c hc 𝔱 x π mt ⟨p1, p2, aux_sym_838⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have aux_sym_1303 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := aux_lem_2174 (connectedComponentIn_subset _ _ mt.1.1) (aux_lem_21089 mt.1.2.2 fun a u => aux_sym_1303 a u _ m)
  have pc := congrArg (aux_sym_8633 ℂ) (aux_sym_838 _ m)
  have aux_sym_1197 := alg_hom_eq_lem_45 (L := D.L) ℂ (aux_sym_7755 t)
  have hU := aux_sym_1303 _ m
  generalize ad D.L ℚ (aux_sym_7755 t) = A at s l pc aux_sym_1197 hU
  have h := (aux_lem_3426 s).mono (insert_erase_subset 0 _)
  have aux_sym_6612 : ∀ b ∈ (aux_sym_676 A).erase 0, ∃ v ≠ 0, aux_sym_8633 ℂ A *ᵥ v = b • v := fun b u => complex_ne_zero_lem_53 (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := aux_sym_676 A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (card_le_lem_426 (A := A))
  have n0 := notMem_erase 0 (aux_sym_676 A)
  rw [← poly_card_eq_lem_5 s] at l
  generalize (aux_sym_676 A).erase 0 = T at h aux_sym_6612 c1 c0 n0
  obtain ⟨w, aux_sym_7732, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have aux_sym_6643 : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [aux_sym_6643, add_zero, e])
  have le : ∀ b, aux_sym_8633 ℂ A * aux_sym_297 (insert 0 T) A b = b • aux_sym_297 _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.aux_sym_7358, smul_mulVec])
  have R : aux_sym_5292 (aux_sym_8633 ℂ A) (insert 0 T) id (aux_sym_297 (insert 0 T) A) := ⟨fun _ _ => id, h.aux_sym_62, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (aux_sym_8633 ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (aux_sym_8633 ℂ g)) (b • LinearMap.id)
  have aux_sym_6617 : ∀ g b v, v ∈ V g b ↔ aux_sym_8633 ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.aux_sym_62
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.aux_sym_7358 b, fun v => eq_of_complex_lem_257 m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := aux_sym_6612 b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := aux_sym_8621 fun a m => ⟨(aux_sym_6617 _ _ _).2 (by
    rw [alg_hom_complex_eq_lem_22, hU a m, zero_smul]; exact funext fun _ => map_zero _), (aux_sym_6617 _ _ _).2 (by rw [alg_hom_complex_eq_lem_22, p2 a m, one_smul])⟩
  have aux_sym_8753 := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : aux_sym_297 (insert 0 T) A 0 = aux_sym_8633 ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.aux_lem_290 pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (aux_sym_6617 _ _ _).1 (this.ge (h.aux_sym_7358 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, eq_of_complex_lem_257 z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * aux_sym_297 (insert 0 T) A b = (w b : ℂ) • aux_sym_297 (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • aux_sym_297 _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.aux_lem_4925 z, smul_zero], smul_mul_assoc, R.aux_decl_110]⟩
  have d2 := R.aux_lem_290 (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, aux_sym_8633 ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← eq_of_complex_lem_257 u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := eq_of_matrix_lem_467 D.mem (δ := δ) (h.ext (f := aux_sym_5248 D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ aux_sym_5248 D.L ℂ) fun a aux_sym_9440 u aux_sym_538 => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b aux_sym_9404 v ev => by
        have e : aux_sym_8633 ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [aux_sym_1197] at aux_sym_538 ev ⊢
          rw [aux_sym_211, aux_sym_538, ev, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a aux_sym_9440 u aux_sym_538, d3 b aux_sym_9404 v ev, aux_sym_8511, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.aux_sym_208 e z) _ e, ← (hw a aux_sym_9440 b aux_sym_9404 _ (h.aux_sym_208 e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, aux_sym_297 (insert 0 T) A a = aux_sym_297 _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have aux_sym_1305 := (fb 0 z0).trans e0
  rw [aux_sym_6643] at aux_sym_1305
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, aux_sym_297 (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => aux_sym_7732 b) _).trans h.aux_sym_62, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, aux_sym_1305⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ aux_sym_6643)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.aux_sym_7358 b (Pi.single a 1)⟩
    have : ∀ a a', aux_sym_297 (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [aux_sym_1305, show (aux_sym_8633 ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← alg_hom_eq_lem_45, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, aux_sym_1303 _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end aux_sym_6671.aux_sym_4504.A
