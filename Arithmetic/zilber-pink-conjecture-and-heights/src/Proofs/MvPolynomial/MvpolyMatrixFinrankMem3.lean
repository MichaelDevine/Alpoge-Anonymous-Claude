module
public import Proofs.MvPolynomial.MvpolySubmoduleRingHomLe3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : aux_sym_584)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep}

private theorem aux_mem_lem_579 (h : Q ∈ submoduleDef_45 p dep K ω γ) (hγ : γ < γ') : Q ∈ submoduleDef_41 p dep K ω γ' :=
  aux_iff_lem_1151.2 fun a ha => (aux_sym_6919.1 h a ha).trans_lt hγ
private theorem aux_mem_lem_2563 (h : Q ∈ submoduleDef_41 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDef_41 p dep K ω γ' :=
  aux_iff_lem_1151.2 fun a ha => (aux_iff_lem_1151.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem eval_of_finset_lem (z : AuxNs4096.aux_sym_3628 ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    aux_sym_8427 p _ K N ((aux_sym_7815.atom (AuxNs4792.t z T θ)).eval (submoduleDef_116 p K m N)) =
      submoduleComapDef _ K (wittDef_21 p K z) (aux_sym_5845 T) (θ * N) ⊓ aux_sym_8139 p _ K N := eq_of_submodule_lem_11 _

omit [CharP K p] in
private theorem eval_of_nnreal_lem (ω : Fin 7 → NNReal) (γ : ℝ) :
    aux_sym_8427 p _ K N ((aux_sym_7815.atom (AuxNs4792.c ω γ)).eval (submoduleDef_116 p K m N)) =
      submoduleDef_41 p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ aux_sym_8139 p _ K N := eq_of_submodule_lem_11 _

private theorem eval_eq_lem_85 {α L : Type} [Lattice L] (f : α → L) (x y : aux_sym_7815 α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem eval_eq_lem_76 {γ : ℝ} :
    aux_sym_8427 p _ K N ((aux_sym_584.o γ).eval (submoduleDef_116 p K m N)) = submoduleDef_80 p _ K (aux_sym_5845 {6}) (γ * N) ⊓ aux_sym_8139 p _ K N := by
  rw [aux_sym_584.o, eval_of_finset_lem, aux_eq_zero_lem_1313, aux_eq_lem_5123]

theorem eval_le_lem_22 (v : Fin 3) (e : ℕ) :
    submoduleIInfDef_4 p K m v e (5 * c.θ * N) ⊓ aux_sym_8139 p _ K N ≤ aux_sym_8427 p _ K N ((c.a v e).eval (submoduleDef_116 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submoduleIInfDef_4, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [aux_sym_584.a, eval_iff_of_submodule_list_lem]
  refine ⟨by rw [eval_of_finset_lem]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [eval_of_finset_lem]; exact ⟨h1 z, h2⟩

theorem eval_le_lem_7 (v : Fin 3) :
    submoduleFinsetIInfDef p K m v (3 * (c.θ * N)) ⊓ aux_sym_8139 p _ K N ≤ aux_sym_8427 p _ K N ((c.d v).eval (submoduleDef_116 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submoduleFinsetIInfDef, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [aux_sym_584.d, eval_iff_of_submodule_list_lem]
  refine ⟨by rw [eval_of_finset_lem, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [eval_of_finset_lem, mul_assoc]; exact ⟨h1 z, h2⟩

theorem eval_mem_lem_3 {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.aux_sym_2856 ≤ 1) (hb : c.aux_sym_7745 ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.aux_sym_2856 + c.aux_sym_7745) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} (hP : P ∈ aux_sym_5976 p K m (c.r₀ ^ 2) l T s) {R : AuxStruct4 K (auxDef_13604 (m + 1))}
    (h1 : R ∈ submoduleDef_45 p _ K 1 ρ) (h2 : R ∈ submoduleDef_41 p _ K (aux_sym_5845 {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ submoduleDef_45 p _ K (aux_sym_5845 {0, 1}) (4 * (c.θ * N))) :
    aux_sym_240 p K m P * R ∈ aux_sym_8427 p _ K N (c.k₁.eval (submoduleDef_116 p K m N)) := by
  have hP1 := (aux_iff_lem_707.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have h_step_50906 : aux_sym_240 p K m P * R ∈ aux_sym_8139 p _ K N := aux_mem_lem_579 (aux_sym_3570 (aux_mem_lem_1190 (ω := 1)
    (by convert aux_le_lem_4791 hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : aux_sym_240 p K m P ∈ submoduleDef_45 p _ K (fun l => (c.w₁ l : ℝ)) ((c.aux_sym_2856 + c.aux_sym_7745) * (T * (l + s))) := by
    refine aux_mem_lem_1190 (aux_sym_6919.2 fun a ha => ?_)
    have h0 := aux_sym_6919.1 (hP1 0) a ha; have h_step_48525 := aux_sym_6919.1 (hP1 1) a ha
    rw [aux_eq_lem_1495]
    simp only [aux_sym_584.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.aux_sym_2856, NNReal.coe_nonneg c.aux_sym_7745]
  have h_step_28865 : R ∈ submoduleDef_45 p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := aux_sym_6919.2 fun a ha =>
    (aux_lem_31732 (fun l => by fin_cases l <;> simp [aux_sym_584.w₁, aux_sym_5845] <;> assumption_mod_cast) a).trans
      (aux_sym_6919.1 h3 a ha)
  rw [aux_sym_584.k₁, eval_iff_of_submodule_list_lem, (eval_eq_lem_85 _ _ _).1, eq_of_submodule_lem_16]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [aux_sym_584.h, eval_of_nnreal_lem, aux_eq_lem_370]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (aux_mem_lem_2493 (aux_mem_lem_1190 (ω := aux_sym_5845 {4, 5, 6})
      (γ := 0) (aux_sym_6919.2 fun a _ => by rw [aux_eq_lem_1495]; simp [aux_sym_5845])) h2), h_step_50906⟩
  · rw [eval_of_nnreal_lem]; exact ⟨aux_mem_lem_579 (aux_sym_3570 hW h_step_28865) hγ, h_step_50906⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, aux_sym_584.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, aux_sym_5187⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast aux_sym_5187
  rw [(eval_eq_lem_85 _ _ _).2, eq_of_submodule_lem_50]
  exact SetLike.le_def.1 (sup_le_sup (eval_le_lem_22 c q.1 q.2) eval_eq_lem_76.ge) (aux_mem_lem_168 he1
    ((aux_iff_lem_707.1 hP).2 q.1 q.2 he1 aux_sym_5187) (aux_le_lem_4791 hP) h1 (by linarith) (hg q.2 he1 aux_sym_5187)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem eval_mem_of_mvpoly_lem_7 {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : aux_sym_2528 p _ K h ∈ submoduleDef_110 p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.aux_sym_2856 ≤ 3 / 5) (hb : c.aux_sym_7745 ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.aux_sym_2856 + c.aux_sym_7745) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (h_step_49616 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : AuxStruct4 K (auxDef_13604 (m + 1))} (hQ : Q ∈ submoduleDef_41 p _ K 1 (c.θ * N)) :
    aux_sym_9571 p K m G' * Q ∈ aux_sym_8427 p _ K N (c.k₂.eval (submoduleDef_116 p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.aux_sym_2856 : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.aux_sym_7745 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ submoduleDef_41 p _ K ω (c.θ * N) := fun ω hω =>
    aux_iff_lem_1151.2 fun a ha => (aux_lem_31732 hω a).trans_lt (aux_iff_lem_1151.1 hQ a ha)
  have h_step_50906 : aux_sym_9571 p K m G' * Q ∈ aux_sym_8139 p _ K N :=
    aux_mem_lem_2563 (aux_mem_lem_2493 (aux_mem_lem_917 (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [aux_sym_584.k₂, eval_iff_of_submodule_list_lem, (eval_eq_lem_85 _ _ _).1, eq_of_submodule_lem_16]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [aux_sym_584.h, eval_of_nnreal_lem, aux_eq_lem_370]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (aux_mem_lem_2493 (aux_mem_lem_917
      (ω := aux_sym_5845 {4, 5, 6}) (τ := 0) G' (by simp [aux_sym_5845]) (by simp [aux_sym_5845]))
      (hQ' _ fun l => by simp only [aux_sym_5845]; split_ifs <;> norm_num)), h_step_50906⟩
  · rw [eval_of_nnreal_lem]; refine ⟨aux_mem_lem_2563 (aux_mem_lem_2493 (aux_mem_lem_917 (τ := 3 / 5) G' (by simpa [aux_sym_584.w₂] using ha')
      (by simpa [aux_sym_584.w₂] using hb')) (hQ' _ fun l => ?_)) h_step_49616, h_step_50906⟩
    fin_cases l <;> simp [aux_sym_584.w₂] <;> linarith
  obtain ⟨v, aux_sym_6589, rfl⟩ := List.mem_map.1 hx
  have aux_sym_10642 : v ≠ 0 := by rintro rfl; simp at aux_sym_6589
  rw [(eval_eq_lem_85 _ _ _).2, (eval_eq_lem_85 _ _ _).2, eq_of_submodule_lem_50, eq_of_submodule_lem_50]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (eval_le_lem_7 c v)) eval_eq_lem_76.ge)
    (mem_of_mvpoly_submodule_lem_6 (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) aux_sym_10642 h0 hh hδ hG hθ
      (by linarith) aux_le_lem_4791 hc (fun P hP R h1 h2 h3 => eval_mem_lem_3 c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem finrank_finset_le_of_submodule_lem {b : Submodule K (aux_sym_5392 p (auxDef_13604 (m + 1)) K N)} {F : AuxStruct4 K (auxDef_13604 (m + 1))}
    {y : aux_sym_3628 p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ submoduleDef_41 p _ K 1 θ, F * Q ∈ aux_sym_8427 p _ K N b) :
    (Module.finrank K (submoduleDef_41 p (auxDef_13604 (m + 1)) K 1 θ) : ℝ) ≤
      finrankSubmoduleDef_10 (aux_decl_558 p _ K N (submoduleComapDef _ K y (aux_sym_5845 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [finrankSubmoduleDef_10]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (submoduleDef_41 p _ K 1 θ)).finrank_eq]
  norm_cast
  refine finrank_le_of_submodule_lem_7 (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [eq_of_submodule_lem_11] at h
  have e1 : aux_sym_5845 (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [aux_sym_5845]
  have h2 := aux_mem_lem_1140 hF (by rw [← e1]; exact h.1)
  have h4 : aux_sym_79 _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (aux_iff_lem_1151.1 (aux_mem_lem_2768 (fun _ => zero_le_one) y hQ) a ha)
      (aux_iff_lem_549.1 (id h2 : _ ∈ submoduleDef_80 p _ K 1 θ) a ha))
  have h5 := congrArg (aux_sym_79 _ K (-y)) h4
  rw [← aux_eq_lem_2881, neg_add_cancel, aux_eq_lem_9178, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end aux_sym_4249.AuxNs4096.aux_sym_9450
