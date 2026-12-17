module

public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureFilterEnnrealEq10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5986
open aux_sym_10020 AuxNs355 aux_sym_3844

section AuxStruct247
variable {K : Type} [Field K] {N : aux_sym_3844.{0} K} {Γ T : Type}

def auxDef_7151 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) ((x i).step (α i))

theorem eq_of_matrix_lem_408 {N' : aux_sym_3844.{0} K} (φ : N.toAuxStruct26.Hom N'.toAuxStruct26)
    (h : ∀ A : N.Sub Unit, aux_sym_6360 (M := N') (φ.app Unit A) = aux_sym_6360 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (auxDef_7151 t x α) = auxDef_7151 t (fun i => aux_decl_926 φ h (x i)) α := by
  simp only [auxDef_7151, aux_sym_3844.i_sup_eq_lem_26, AuxStruct26.Hom.aux_eq_lem_5192, aux_sym_3844.aux_eq_lem_13902]
def matrixDef_274 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    aux_sym_6360 (auxDef_7151 t (fun i => x (σ g (a i))) α) = aux_sym_6360 (auxDef_7151 t (fun i => x (a i)) α)

private theorem aux_lem_33034 {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, aux_sym_6440.aux_sym_8603]
  | some q => rfl

theorem aux_eq_lem_9191 {x : T → N.F} {σ : Γ → T → T} (inv : matrixDef_274 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.aux_sym_995 (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toAuxStruct26.Hom N.toAuxStruct26, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), aux_sym_6360 (M := N) (ψ.app ι A) = aux_sym_6360 A := by
  refine (aux_sym_3844.aux_lem_83 N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (aux_sym_3844.aux_sym_995.mono
      (Set.range_subset_iff.2 fun q => aux_sym_3844.aux_sym_7752 (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [aux_lem_33034 ho, aux_lem_33034 (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem aux_eq_lem_13699 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : matrixDef_274 x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : aux_sym_3844.{0} K) (φ : M₀.toAuxStruct26.Hom N.toAuxStruct26)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), aux_sym_6360 (M := N) (φ.app ι S) = aux_sym_6360 S)
      (a : AuxStruct247 Γ M₀) (x₀ : T → M₀.F),
      M₀.aux_sym_127 = N.aux_sym_127 ∧ (∀ τ, aux_decl_926 φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.aux_sym_4638 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (aux_decl_926 (N.auxDef_11972 𝒰) (aux_lem_20558 Unit)) := fun τ => by
    rw [aux_sym_3844.aux_eq_lem_15461]
    exact fun α => aux_sym_3844.aux_sym_7752 (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : matrixDef_274 x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← aux_lem_20558 κ, ← aux_lem_20558 κ,
      eq_of_matrix_lem_408 _ (aux_lem_20558 Unit), eq_of_matrix_lem_408 _ (aux_lem_20558 Unit)]
    simpa only [hx₀] using inv g t b α
  have h_step_39593 : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).aux_sym_995 (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    aux_sym_3844.aux_eq_lem_6981 (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (aux_sym_6440.step · q.2) (hx₀ q.1)⟩)
  have h_step_36334 : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (aux_sym_3844.aux_lem_16599 _ _).injective (by rw [hx₀, ho, aux_sym_3844.aux_eq_zero_lem_1355])
  have h_step_48948 : x₀ o = 0 := by simpa only [one] using h_step_36334 1
  choose ψ hψ aux_sym_10934 using fun g => aux_eq_lem_9191 inv₀ h_step_48948 h_step_36334 h_step_39593 g
  have aux_sym_3753 : ψ 1 = AuxStruct26.Hom.aux_decl_6 _ := aux_sym_3844.aux_eq_lem_6935 h_step_39593 (aux_sym_10934 1) (aux_sym_3844.AuxNs2400.aux_decl_6 _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, AuxStruct26.Hom.aux_sym_300])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    aux_sym_3844.aux_eq_lem_6935 h_step_39593 (aux_sym_10934 _) (aux_sym_3844.AuxNs2400.comp (aux_sym_10934 h) (aux_sym_10934 g))
      (Set.forall_mem_range.2 fun q => by simp only [AuxStruct26.Hom.aux_sym_88, hψ, mul])
  exact ⟨N.gen 𝒰, N.auxDef_11972 𝒰, aux_lem_20558,
    ⟨⟨ψ, fun _ _ _ => by rw [aux_sym_3753, AuxStruct26.Hom.aux_sym_300], fun _ _ _ _ _ => by rw [hmul, AuxStruct26.Hom.aux_sym_88]⟩,
      aux_sym_10934⟩, x₀, aux_lem_20558.aux_sym_127.symm, hx₀,
    fun g τ => aux_sym_6440.ext (funext fun α => hψ g τ α)⟩
end AuxStruct247

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := auxDef_270 p ⊕ {φ : AuxNs781 p // AuxNs5229 p φ}

theorem aux_lem_22148 (g : AuxNs6406 p) {φ : AuxNs781 p} (h : AuxNs5229 p φ) :
    AuxNs5229 p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem iff_of_zmod_lem_7 {c : ZMod p} (hc : c ≠ 0) {φ : AuxNs781 p} :
    AuxNs5229 p (c • φ) ↔ AuxNs5229 p φ := by
  simp [AuxNs5229, hc]
theorem aux_lem_23404 (i : ℕ) : AuxNs5229 p (finsuppDef_53 p i) := by
  refine ⟨fun h => by simpa [finsuppDef_53, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [finsuppDef_53, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem aux_lem_10369 : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := by
  refine ⟨fun h => by simpa [finsuppDef_53, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [finsuppDef_53, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : AuxNs6406 p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, aux_lem_22148 g φ.2⟩

private theorem aux_eq_lem_3549 (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : AuxNs6406 p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

structure AuxNs4094 {N : aux_sym_3844.{0} (aux_sym_7932 p)} (F : auxDef_270 p → N.F) (H : AuxNs781 p → N.F) : Prop where
  aux_sym_7334 : F 0 = 0
  inv : matrixDef_274 (Sum.elim F fun φ => H φ.1) Tag.move
  aux_sym_3689 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  aux_sym_6056 : ∀ (c : ZMod p) φ, c ≠ 0 → AuxNs5229 p φ → H (c • φ) = H φ
  mean : (F (e p 0)).aux_sym_181 = 0
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 (F (e p 0)) (H (finsuppDef_53 p 0))
  aux_sym_4337 : aux_sym_6129 (F (e p 0)) (F (e p 1)) = 0
  fld_2261 : aux_sym_6129 (F (e p 0)) (H (finsuppDef_53 p 1)) = 0
  fld_1046 : aux_sym_6129 (H (finsuppDef_53 p 0)) (H (finsuppDef_53 p 1)) = 0
  aux_sym_4246 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  fld_2887 : H (finsuppDef_53 p 0 + finsuppDef_53 p 1) ⊞₂ H (finsuppDef_53 p 1) = H (finsuppDef_53 p 0) ⊞₂ H (finsuppDef_53 p 1)

open Classical in
theorem AuxNs4094.aux_lem_29367 {N : aux_sym_3844.{0} (aux_sym_7932 p)} (hN : N.aux_sym_127 = 1) {F : auxDef_270 p → N.F}
    {H : AuxNs781 p → N.F} (h : AuxNs4094 F H) :
    ∃ Z : AuxNs857 p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, AuxNs5229 p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @aux_eq_lem_13699 (aux_sym_7932 p) _ N (AuxNs6406 p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      aux_eq_lem_3549 move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.aux_sym_7334]
  have inj := (aux_sym_3844.aux_lem_16599 j (hj Unit)).injective
  have I : ∀ τ τ', aux_sym_6129 (x₀ τ) (x₀ τ') =
      aux_sym_6129 (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← aux_sym_3844.aux_eq_lem_5471 j (hj Unit), hx, hx]
  let X : AuxNs112 a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : AuxNs5229 p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      fld_196 := fun g d _ => ha g (.inl d)
      fld_2958 := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (aux_lem_22148 g hψ)]; exact ha g _
      aux_sym_3689 := fun c d hc => inj (by rw [hx, hx]; exact h.aux_sym_3689 c d hc)
      aux_sym_6056 := fun c ψ hc => by
        by_cases hψ : AuxNs5229 p ψ
        · simp only [dif_pos hψ, dif_pos ((iff_of_zmod_lem_7 hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.aux_sym_6056 c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (iff_of_zmod_lem_7 hc).1 hψ)]
      mean := by rw [← aux_sym_3844.aux_eq_lem_761 j (hj Unit), hx]; exact h.mean
      aux_sym_2786 := by
        simp only [dif_pos (aux_lem_23404 0)]
        rw [← aux_sym_3844.aux_iff_lem_1520 j (hj Unit), hx, hx]; exact h.aux_sym_2786
      aux_sym_4337 := (I _ _).trans h.aux_sym_4337
      fld_2261 := by simp only [dif_pos (aux_lem_23404 1)]; exact (I _ _).trans h.fld_2261
      fld_1046 := by
        simp only [dif_pos (aux_lem_23404 0), dif_pos (aux_lem_23404 1)]
        exact (I _ _).trans h.fld_1046
      aux_sym_4246 := inj (by simp only [aux_sym_3844.aux_sym_1736, hx]; exact h.aux_sym_4246)
      fld_2887 := by
        simp only [dif_pos aux_lem_10369, dif_pos (aux_lem_23404 0), dif_pos (aux_lem_23404 1)]
        exact inj (by simp only [aux_sym_3844.aux_sym_1736, hx]; exact h.fld_2887) }
  have hm₀ : M₀.aux_sym_127 = 1 := hm.trans hN
  obtain ⟨B⟩ := aux_sym_1256.aux_lem_29367 hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (AuxNs857.aux_eq_lem_782 _ hd).trans (hx (.inl d)),
    fun ψ hψ => (AuxNs857.aux_lem_632 _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end aux_sym_4249.aux_sym_1256.AuxNs5986
