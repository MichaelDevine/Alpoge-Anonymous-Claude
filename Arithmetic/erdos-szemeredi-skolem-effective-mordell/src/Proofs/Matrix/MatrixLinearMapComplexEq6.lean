import Proofs.NumberField.NumberFieldMatrixFinrank7

open aux_sym_1701 aux_sym_9917 aux_sym_4240.aux_sym_7528 Matrix Module
noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs4731

variable {m : ℕ}

theorem eq_of_matrix_complex_lem_215 (τ : Matrix (Fin m) (Fin m) ℂ) (a : aux_sym_9092 (Fin m)) :
    AuxNs2092.K.aux_sym_5201 τ (aux_sym_152 a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def auxDef_13317 (τ : Matrix (Fin m) (Fin m) ℂ) : aux_sym_9092 (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => AuxNs2092.K.aux_sym_5201 τ (aux_sym_152 a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [eq_of_matrix_complex_lem_215, eq_of_matrix_complex_lem_215, eq_of_matrix_complex_lem_215, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem eq_of_matrix_complex_lem_12 (τ : Matrix (Fin m) (Fin m) ℂ) (a : aux_sym_9092 (Fin m)) :
    auxDef_13317 τ a = AuxNs2092.K.aux_sym_5201 τ (aux_sym_152 a) := rfl

theorem eq_of_matrix_complex_lem_244 (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.aux_sym_5201 τ q = auxDef_13317 τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [eq_of_matrix_complex_lem_12, eq_of_matrix_complex_lem_215]
  ext i
  simp [Dual.aux_sym_5201, fromCols_mulVec, Function.comp_def]

theorem eq_of_matrix_complex_lem_146 (τ : Matrix (Fin m) (Fin m) ℂ) (b : aux_sym_9092 (Fin m)) :
    Dual.aux_sym_5201 τ (Sum.elim b.1 b.2) = auxDef_13317 τ b := by
  rw [eq_of_matrix_complex_lem_244, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem aux_sym_9777 (l q : Fin m ⊕ Fin m → ℚ) :
    aux_sym_71 l q = aux_sym_4960 (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [aux_sym_71, aux_sym_4960, dotProduct, Finset.sum_sub_distrib]

theorem aux_eq_lem_9500 (a b : aux_sym_9092 (Fin m)) : aux_sym_4960 a b = -aux_sym_4960 b a := by
  unfold aux_sym_4960
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem of_matrix_complex_lem_35 {τ : Matrix (Fin m) (Fin m) ℂ} {b : aux_sym_9092 (Fin m)} (h : b ∈ aux_sym_1701.AuxStruct291 _) :
    AuxNs5872 τ 1 (auxDef_13317 τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [eq_of_matrix_complex_lem_244]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem eq_of_matrix_complex_lem_298 {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : AuxNs5872 τ 1 z) :
    ∃ b ∈ aux_sym_1701.AuxStruct291 (Fin m), z = auxDef_13317 τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [eq_of_matrix_complex_lem_244]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def aux_sym_4519 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem aux_eq_lem_16519 {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (aux_sym_4519 a x p) = aux_sym_4519 a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [aux_sym_4519, map_sub, map_sum, map_zsmul]

theorem sum_eq_of_matrix_lem_32 {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : aux_sym_4519 a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [aux_sym_4519, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end AuxNs4731

open AuxNs4731 in
theorem aux_decl_629 : AuxNs4731 := by
  intro g l Ω W L φ Λ h_step_13820 _ iso aux_sym_1139 ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have h_step_49449 : ∀ w, Ψ w = aux_sym_4519 a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, aux_sym_4519, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (auxDef_13317 W b) = fun p => auxDef_13317 Ω (aux_sym_4519 a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [h_step_49449, aux_eq_lem_16519]
    exact congrArg (fun x => aux_sym_4519 a x p) (funext fun k => (hN k b).symm)
  have aux_sym_6565 : ∀ y : Bool × Fin 4 → aux_sym_9092 (Fin g), ∃ b, aux_sym_4519 a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := aux_sym_1139 (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (aux_sym_4519 a) (funext hb)).trans (sum_eq_of_matrix_lem_32 a y)⟩
  obtain ⟨P, hP⟩ := AuxNs2092.K.aux_sym_4990.aux_lem_29120 h_step_13820
  have dense : DenseRange fun y : Bool × Fin 4 → aux_sym_9092 (Fin g) => fun p => auxDef_13317 Ω (y p) := by
    have hd : DenseRange (auxDef_13317 Ω) := by
      have : ⇑(auxDef_13317 Ω) = P ∘ aux_sym_152 := funext fun b => (congrFun hP (aux_sym_152 b)).symm
      rw [this]
      exact P.surjective.denseRange.comp aux_lem_32952 P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have aux_sym_625 : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := aux_sym_6565 y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 aux_sym_625
  let e := LinearEquiv.ofBijective Ψ ⟨inj, aux_sym_625⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have h_step_54423 : ∀ b ∈ L, auxDef_13317 Ω b ∈ Λ := fun b h => by
    rw [← eq_of_matrix_complex_lem_146]
    exact (hL b).2 h
  have h_step_27305 : ∀ z ∈ Λ, ∃ r ∈ L, z = auxDef_13317 Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := eq_of_matrix_complex_lem_298 (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [eq_of_matrix_complex_lem_146]
    exact h
  have dual : ∀ c, aux_sym_574 L c → AuxNs1177 Ω Λ (auxDef_13317 Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (eq_of_matrix_complex_lem_146 Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.aux_sym_5201 Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [aux_sym_9777, Sum.elim_comp_inl, Sum.elim_comp_inr, aux_eq_lem_9500, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.aux_sym_5201 Ω l ∈ Λ → ∃ k : ℤ, aux_sym_71 l q = k) →
      aux_sym_574 L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [aux_sym_9777, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [aux_eq_lem_9500, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := eq_of_matrix_complex_lem_298 hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (auxDef_13317 W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨h_step_54423 _ s.2, dual _ s.1⟩
  · choose r hr aux_sym_5656 using fun j => h_step_27305 _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.aux_sym_5201 Ω q ∧
        ∀ l, Dual.aux_sym_5201 Ω l ∈ Λ → ∃ k : ℤ, aux_sym_71 l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := aux_sym_6565 fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = auxDef_13317 W b := by
      have : z = Ψ (auxDef_13317 W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact aux_sym_5656 j
        · exact (eq' j).trans (eq_of_matrix_complex_lem_244 Ω (q j))
      rw [this, hT']
    rw [e]
    refine of_matrix_complex_lem_35 ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [aux_sym_4519, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end aux_sym_5167.aux_sym_6953.Dual
