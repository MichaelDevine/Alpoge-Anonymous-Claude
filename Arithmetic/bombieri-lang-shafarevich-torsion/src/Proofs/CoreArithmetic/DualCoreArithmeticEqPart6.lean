import Proofs.AbelianHeights.DualMatrixSumIff

open PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module
noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace CoreArithmeticNs2770

variable {m : ℕ}

theorem core_arithmetic_eq_of_matrix_lem_632 (τ : Matrix (Fin m) (Fin m) ℂ) (a : PolynomialRingsStruct384 (Fin m)) :
    CoreArithmeticNs1168.K.convex_measure_exists_lem_240 τ (linear_recurrence_eq_of_computable_lem a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def IsMatrixEqPred68 (τ : Matrix (Fin m) (Fin m) ℂ) : PolynomialRingsStruct384 (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => CoreArithmeticNs1168.K.convex_measure_exists_lem_240 τ (linear_recurrence_eq_of_computable_lem a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [core_arithmetic_eq_of_matrix_lem_632, core_arithmetic_eq_of_matrix_lem_632, core_arithmetic_eq_of_matrix_lem_632, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem core_arithmetic_eq_of_matrix_lem_44 (τ : Matrix (Fin m) (Fin m) ℂ) (a : PolynomialRingsStruct384 (Fin m)) :
    IsMatrixEqPred68 τ a = CoreArithmeticNs1168.K.convex_measure_exists_lem_240 τ (linear_recurrence_eq_of_computable_lem a) := rfl

theorem core_arithmetic_eq_of_matrix_lem_698 (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.convex_measure_exists_lem_240 τ q = IsMatrixEqPred68 τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [core_arithmetic_eq_of_matrix_lem_44, core_arithmetic_eq_of_matrix_lem_632]
  ext i
  simp [Dual.convex_measure_exists_lem_240, fromCols_mulVec, Function.comp_def]

theorem core_arithmetic_eq_of_matrix_lem_426 (τ : Matrix (Fin m) (Fin m) ℂ) (b : PolynomialRingsStruct384 (Fin m)) :
    Dual.convex_measure_exists_lem_240 τ (Sum.elim b.1 b.2) = IsMatrixEqPred68 τ b := by
  rw [core_arithmetic_eq_of_matrix_lem_698, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem core_arithmetic_eq_lem_22800 (l q : Fin m ⊕ Fin m → ℚ) :
    derivDef_2 l q = IsMatrixSumEqPred2 (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [derivDef_2, IsMatrixSumEqPred2, dotProduct, Finset.sum_sub_distrib]

theorem matrix_mem_lem_162 (a b : PolynomialRingsStruct384 (Fin m)) : IsMatrixSumEqPred2 a b = -IsMatrixSumEqPred2 b a := by
  unfold IsMatrixSumEqPred2
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem core_arithmetic_prop_of_matrix_lem_32 {τ : Matrix (Fin m) (Fin m) ℂ} {b : PolynomialRingsStruct384 (Fin m)} (h : b ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) :
    MatrixLinearNs2484 τ 1 (IsMatrixEqPred68 τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [core_arithmetic_eq_of_matrix_lem_698]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem core_arithmetic_exists_of_matrix_lem_30 {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : MatrixLinearNs2484 τ 1 z) :
    ∃ b ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin m), z = IsMatrixEqPred68 τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [core_arithmetic_eq_of_matrix_lem_698]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def wittSubspaceDef_454 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1382 {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (wittSubspaceDef_454 a x p) = wittSubspaceDef_454 a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [wittSubspaceDef_454, map_sub, map_sum, map_zsmul]

theorem core_arithmetic_prop_of_matrix_lem_48 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : wittSubspaceDef_454 a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [wittSubspaceDef_454, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end CoreArithmeticNs2770

open CoreArithmeticNs2770 in
theorem core_arithmetic_eq_lem_8322 : CoreArithmeticNs2770 := by
  intro g l Ω W L φ Λ h_eq_hyp_2422 _ iso combinatorics_graph_eq_lem_462 ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have h_step_hyp_55826 : ∀ w, Ψ w = wittSubspaceDef_454 a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, wittSubspaceDef_454, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (IsMatrixEqPred68 W b) = fun p => IsMatrixEqPred68 Ω (wittSubspaceDef_454 a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [h_step_hyp_55826, polynomial_rings_eq_of_mvpoly_poly_lem_1382]
    exact congrArg (fun x => wittSubspaceDef_454 a x p) (funext fun k => (hN k b).symm)
  have core_arithmetic_le_of_exp_norm_lem : ∀ y : Bool × Fin 4 → PolynomialRingsStruct384 (Fin g), ∃ b, wittSubspaceDef_454 a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := combinatorics_graph_eq_lem_462 (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (wittSubspaceDef_454 a) (funext hb)).trans (core_arithmetic_prop_of_matrix_lem_48 a y)⟩
  obtain ⟨P, hP⟩ := CoreArithmeticNs1168.K.MatrixLinearNs1282.polynomial_rings_prop_lem_1754 h_eq_hyp_2422
  have dense : DenseRange fun y : Bool × Fin 4 → PolynomialRingsStruct384 (Fin g) => fun p => IsMatrixEqPred68 Ω (y p) := by
    have hd : DenseRange (IsMatrixEqPred68 Ω) := by
      have : ⇑(IsMatrixEqPred68 Ω) = P ∘ linear_recurrence_eq_of_computable_lem := funext fun b => (congrFun hP (linear_recurrence_eq_of_computable_lem b)).symm
      rw [this]
      exact P.surjective.denseRange.comp core_arithmetic_exists_lem_1374 P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have artin_galois_eq_of_matrix_lem : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := core_arithmetic_le_of_exp_norm_lem y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 artin_galois_eq_of_matrix_lem
  let e := LinearEquiv.ofBijective Ψ ⟨inj, artin_galois_eq_of_matrix_lem⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have h_mem_hyp_4220 : ∀ b ∈ L, IsMatrixEqPred68 Ω b ∈ Λ := fun b h => by
    rw [← core_arithmetic_eq_of_matrix_lem_426]
    exact (hL b).2 h
  have h_exists_hyp_240 : ∀ z ∈ Λ, ∃ r ∈ L, z = IsMatrixEqPred68 Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := core_arithmetic_exists_of_matrix_lem_30 (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [core_arithmetic_eq_of_matrix_lem_426]
    exact h
  have dual : ∀ c, LinearRecurrenceNs14 L c → TorusFourierNs6 Ω Λ (IsMatrixEqPred68 Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (core_arithmetic_eq_of_matrix_lem_426 Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.convex_measure_exists_lem_240 Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [core_arithmetic_eq_lem_22800, Sum.elim_comp_inl, Sum.elim_comp_inr, matrix_mem_lem_162, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.convex_measure_exists_lem_240 Ω l ∈ Λ → ∃ k : ℤ, derivDef_2 l q = k) →
      LinearRecurrenceNs14 L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [core_arithmetic_eq_lem_22800, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [matrix_mem_lem_162, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := core_arithmetic_exists_of_matrix_lem_30 hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (IsMatrixEqPred68 W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨h_mem_hyp_4220 _ s.2, dual _ s.1⟩
  · choose r hr coreArithmeticDef_1504 using fun j => h_exists_hyp_240 _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.convex_measure_exists_lem_240 Ω q ∧
        ∀ l, Dual.convex_measure_exists_lem_240 Ω l ∈ Λ → ∃ k : ℤ, derivDef_2 l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := core_arithmetic_le_of_exp_norm_lem fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = IsMatrixEqPred68 W b := by
      have : z = Ψ (IsMatrixEqPred68 W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact coreArithmeticDef_1504 j
        · exact (eq' j).trans (core_arithmetic_eq_of_matrix_lem_698 Ω (q j))
      rw [this, hT']
    rw [e]
    refine core_arithmetic_prop_of_matrix_lem_32 ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [wittSubspaceDef_454, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end Arithmetic2.AbelianHeights.Dual
