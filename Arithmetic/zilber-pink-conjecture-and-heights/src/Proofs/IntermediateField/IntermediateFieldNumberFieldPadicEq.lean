import Proofs.Padic.PadicPolyMatrixEq9

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d : ℕ} {z : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ}

theorem aux_sym_9727 (h : ¬ l ∣ N) : ‖(N : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : l.Prime).coprime_iff_not_dvd.2 h)
theorem aux_sym_8463 (h : aux_sym_3156 D 𝔱 N z f d) (n : ¬ l ∣ d) : aux_sym_5961 D.L (aux_sym_9275 (aux_sym_7755 z) : aux_sym_3583 D.n ℚ_[l]) := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [aux_sym_9275, aux_sym_7755] using Padic.norm_int_le_one (z i), ?_, f, h.aux_sym_5331.1, ?_, ?_⟩
  · rw [aux_sym_2826 h]
    exact aux_le_lem_10121 (S := (Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] (aux_sym_9275 (aux_sym_7755 z))}).toSubmodule.comap (aux_sym_5248 D.L ℚ_[l])) fun x m => by
      show ad D.L ℚ_[l] (aux_sym_9275 x) ∈ Algebra.adjoin _ _
      rw [aux_sym_6683, aux_sym_6683]; exact aux_sym_3065.B.aux_mem_lem_1247 (Rat.castHom ℚ_[l]) ((h.ker x).2 m)
  · rw [show ad D.L ℚ_[l] (aux_sym_9275 (aux_sym_7755 z)) = (aux_sym_364 ℚ_[l]).toIntAlgHom (ad D.L ℤ z) from
      ((aux_eq_lem_10227 (Int.castRingHom ℚ_[l]) z).trans (congrArg _ (funext fun i => (Rat.cast_intCast _).symm))).symm,
      Polynomial.aeval_algHom_apply, h.aux_sym_5331.2.2.2.1, map_zero]
  · obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h.aux_sym_6495.2.2
    refine ⟨Polynomial.C (d : ZMod l)⁻¹ * u.map (Int.castRingHom _), Polynomial.C (d : ZMod l)⁻¹ * v.map (Int.castRingHom _), ?_⟩
    rw [Polynomial.derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
      Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).1 n), map_one]
theorem aux_mem_lem_855 {x : aux_sym_3583 D.n ℚ} (h : ∀ b ∈ V, ad D.L ℚ x *ᵥ b ∈ V) : aux_sym_9275 x ∈ aux_sym_9307 D.L (aux_sym_1211 l V) := aux_iff_lem_794.2 (aux_sym_6683 (l := l) x ▸ aux_mem_lem_355 h)
theorem aux_decl_188 (s : D.Sub V) (h : D.AuxNs313 V N) (n : ¬ l ∣ N) : ∃ π, aux_sym_1158 D.L π (aux_sym_1211 l V) := by
  obtain ⟨P, p⟩ := aux_sym_2902.aux_exists_lem_143 h
  have aux_sym_3759 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.1.ne'
  obtain ⟨π, e⟩ : ∃ π, π = (N : ℚ)⁻¹ • aux_sym_3395 P := ⟨_, rfl⟩
  have a : ∀ x, π *ᵥ x ∈ V ∧ x - π *ᵥ x ∈ aux_sym_2902.aux_sym_1099 D V := fun x => let ⟨u, v⟩ := (aux_sym_2902.aux_iff_lem_1277.1 p).2 ((N : ℚ)⁻¹ • x)
    ⟨by rwa [e, smul_mulVec, ← mulVec_smul], by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, smul_inv_smul₀ aux_sym_3759, mulVec_smul, ← smul_mulVec, show _ • aux_sym_2902.aux_sym_3395 P = π from e.symm] at v⟩
  have b : ∀ x ∈ V, π *ᵥ x = x := fun x m => (sub_eq_zero.1 (aux_sym_2902.aux_le_lem_10687 p ⟨sub_mem m (a x).1, (a x).2⟩)).symm
  have c : ∀ x y, x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ π *ᵥ y = (π *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    have := aux_sym_2902.aux_iff_lem_1116.1 (a x).2 _ (a y).1
    rwa [aux_sym_2902.aux_decl_12, sub_dotProduct, sub_eq_zero] at this
  refine ⟨aux_decl_38 ℚ_[l] π, (aux_sym_8874 zero_le_one).2 ?_, (map_mul _ _ _).symm.trans (congrArg _ (ext_iff_mulVec.2 fun x =>
    (mulVec_mulVec _ _ _).symm.trans (b _ (a x).1))), ?_, le_antisymm ?_ (aux_le_lem_10121 fun x m => ⟨aux_sym_9275 x, (aux_sym_3727 π x).trans (congrArg _ (b x m))⟩),
    fun x m => aux_iff_lem_794.1 (aux_le_lem_10121 (fun x m => aux_mem_lem_855 (s x m)) m)⟩
  · rw [e, aux_eq_lem_5473, norm_smul, Rat.cast_inv, Rat.cast_natCast, norm_inv, aux_sym_9727 n, inv_one, one_mul]; exact aux_sym_5690 P
  · rw [← aux_eq_lem_6327 (Rat.castHom ℚ_[l]), ← aux_eq_lem_11507, ← map_mul, ← map_mul]
    refine congrArg _ (aux_lem_10768 fun x y => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, c, aux_eq_lem_3627, c, aux_eq_lem_3627]
  · rintro _ ⟨x, rfl⟩
    exact linear_map_iff_lem_7.2 fun φ => (E7.aux_eq_lem_13155 φ π x).symm ▸ (a _).1
theorem finrank_lem (m : f.Monic) (S : Finset ℂ) (h : ∀ z ∈ S, Polynomial.aeval z f = 0) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ f.natDegree ^ S.card := by
  have i : ∀ z, Polynomial.aeval z f = 0 → IsIntegral ℚ (z : ℂ) := fun z p => IsIntegral.tower_top (R := ℤ) ⟨f, m, p⟩
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z p => i z (h z p), ?_⟩
  induction S using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | cons z S n ih =>
    rw [Finset.coe_cons, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_cons, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun x p => h x (by simp [p])))
    rw [IntermediateField.adjoin.finrank (i z (h z (by simp)))]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ)) (by
      rw [Polynomial.aeval_map_algebraMap]; exact h z (by simp)))).trans Polynomial.natDegree_map_le
theorem aux_sym_4696 (h : aux_sym_3156 D 𝔱 N z f d) : let F := IntermediateField.adjoin ℚ (f.rootSet ℂ)
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ (D.n + 1) ^ (D.n + 1) ∧ (∀ σ : aux_sym_5908, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ) ∧ ∀ σ : aux_sym_5908, ∀ x ∈ F, σ x ∈ F := by
  obtain ⟨a, b⟩ := finrank_lem h.aux_sym_5331.1 (f.rootSet_finite ℂ).toFinset fun z p => Polynomial.aeval_eq_zero_of_mem_rootSet (by simpa using p)
  rw [Set.Finite.coe_toFinset] at a b
  have r : ∀ σ : aux_sym_5908, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ := fun σ x p => Polynomial.rootSet_mapsTo σ.toRingHom.toIntAlgHom p
  refine ⟨a, b.trans ((Nat.pow_le_pow_left h.aux_sym_5331.2.1 _).trans (Nat.pow_le_pow_right (by omega) ?_)), r, fun σ =>
    (IntermediateField.adjoin_le_iff (T := .comap σ.toRingHom.toRatAlgHom (.adjoin ℚ (f.rootSet ℂ)))).2 fun x p =>
      show σ x ∈ IntermediateField.adjoin ℚ _ from IntermediateField.subset_adjoin ℚ _ (r σ x p)⟩
  exact (Set.ncard_eq_toFinset_card _ _).ge.trans ((f.ncard_rootSet_le ℂ).trans h.aux_sym_5331.2.1)
theorem aux_eq_lem_157 {C : D.AuxNs171} {y t p} {v : AuxNs5604 p} {E x w δ₀} (st : auxDef_11148) (G : aux_sym_11009 D y V t N) (h : auxDef_5209 C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ aux_sym_251 D V = aux_sym_251 D V ⊔ aux_sym_6077 D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ aux_sym_251 D V, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.aux_sym_3986.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [aux_sym_5935, add_mulVec]
  · rw [aux_iff_lem_1823.1 (s2.ge m.1) s p, G.aux_sym_6069.2.2 c' q c m.2, add_zero]
  · rw [aux_eq_lem_10312 c', aux_iff_lem_1823.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end aux_sym_6671.aux_sym_3065.aux_sym_2249
