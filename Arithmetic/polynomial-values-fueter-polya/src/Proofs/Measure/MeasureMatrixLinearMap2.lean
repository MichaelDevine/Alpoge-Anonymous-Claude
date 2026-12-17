module

public import Proofs.Measure.MeasurableMeasureIntegral5
public import Proofs.Measure.MeasureFilterEnnrealEq5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5986
open aux_sym_10020 AuxNs355 aux_sym_3844

section AuxStruct247
variable {K : Type} [Field K] {N : aux_sym_3844.{0} K} {Γ T : Type}

def auxDef_7151 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) ((x i).step (α i))

theorem eq_of_matrix_lem_408 {N' : aux_sym_3844.{0} K} (φ : N.toAuxStruct26.Hom N'.toAuxStruct26)
    (h : ∀ A : N.Sub Unit, aux_sym_6360 (M := N') (φ.app Unit A) = aux_sym_6360 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (auxDef_7151 t x α) = auxDef_7151 t (fun i => aux_decl_926 φ h (x i)) α := by
  simp only [auxDef_7151, i_sup_eq_lem_26, φ.aux_eq_lem_5192, aux_eq_lem_13902]

def matrixDef_274 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    aux_sym_6360 (auxDef_7151 t (fun i => x (σ g (a i))) α) = aux_sym_6360 (auxDef_7151 t (fun i => x (a i)) α)

theorem aux_eq_lem_9191 {x : T → N.F} {σ : Γ → T → T} (inv : matrixDef_274 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.aux_sym_995 (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toAuxStruct26.Hom N.toAuxStruct26, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), aux_sym_6360 (M := N) (ψ.app ι A) = aux_sym_6360 A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := aux_lem_83 N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, aux_sym_6440.aux_sym_8603]) (by simp [r, hσ, aux_sym_6440.aux_sym_8603]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem aux_eq_lem_13699 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : matrixDef_274 x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : aux_sym_3844.{0} K) (φ : M₀.toAuxStruct26.Hom N.toAuxStruct26)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), aux_sym_6360 (M := N) (φ.app ι S) = aux_sym_6360 S) (a : AuxStruct247 Γ M₀) (x₀ : T → M₀.F),
      M₀.aux_sym_127 = N.aux_sym_127 ∧ (∀ τ, aux_decl_926 φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.aux_sym_4638 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.aux_eq_lem_9667 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => aux_eq_lem_2968 (N.auxDef_11972 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.aux_iff_lem_470 𝒰).2 (N.aux_mem_lem_811 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).aux_sym_995 (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => aux_eq_lem_6981 <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← aux_eq_lem_13902 _ (hφ Unit), hx₀]⟩
  have inv₀ : matrixDef_274 x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, eq_of_matrix_lem_408 _ (hφ Unit), eq_of_matrix_lem_408 _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (aux_lem_16599 _ (hφ Unit)).injective (by rw [hx₀, ho, aux_sym_3844.aux_eq_zero_lem_1355])
  choose ψ hψ hlg using aux_eq_lem_9191 inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.auxDef_11972 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => aux_sym_6440.ext (funext (hψ g τ))⟩
  · refine aux_eq_lem_2181 (ψ 1) (ψ := .aux_decl_6 _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, AuxStruct26.Hom.aux_sym_300]
  · refine aux_eq_lem_2181 (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [AuxStruct26.Hom.aux_sym_88, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [AuxStruct26.Hom.aux_sym_88, hψ, hψ, hψ, mul]
end AuxStruct247

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := auxDef_270 p ⊕ {φ : AuxNs781 p // AuxNs5229 p φ}

theorem aux_lem_22148 (g : AuxNs6406 p) {φ : AuxNs781 p} (h : AuxNs5229 p φ) : AuxNs5229 p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem iff_of_zmod_lem_7 {c : ZMod p} (hc : c ≠ 0) {φ : AuxNs781 p} : AuxNs5229 p (c • φ) ↔ AuxNs5229 p φ := by
  simp only [AuxNs5229, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem aux_lem_23404 (i : ℕ) : AuxNs5229 p (finsuppDef_53 p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [finsuppDef_53, e] using LinearMap.congr_fun h (e p i)
  · simp [finsuppDef_53, e, hn.ne]
theorem aux_lem_10369 : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := by
  refine ⟨fun h => ?_, ((aux_lem_23404 (p := p) 0).2.and (aux_lem_23404 (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [finsuppDef_53, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : AuxNs6406 p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, aux_lem_22148 g φ.2⟩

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
theorem AuxNs4094.aux_lem_29367 {N : aux_sym_3844.{0} (aux_sym_7932 p)} (hN : N.aux_sym_127 = 1) {F : auxDef_270 p → N.F} {H : AuxNs781 p → N.F}
    (h : AuxNs4094 F H) : ∃ Z : AuxNs857 p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, AuxNs5229 p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := aux_eq_lem_13699 (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.aux_sym_7334
  let H₀ : AuxNs781 p → M₀.F := fun φ => if hφ : AuxNs5229 p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have h_step_45831 : ∀ {φ} (hφ : AuxNs5229 p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, aux_decl_926 ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, AuxNs5229 p φ → aux_decl_926 ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [h_step_45831 hφ, hx]; rfl
  have inj := (aux_lem_16599 ι (hι Unit)).injective
  have e₀ := aux_lem_23404 (p := p) 0
  have e₁ := aux_lem_23404 (p := p) 1
  let X : AuxNs112 a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      fld_196 := fun g d _ => move g _
      fld_2958 := fun g φ hφ => by rw [h_step_45831 hφ, h_step_45831 (aux_lem_22148 g hφ), move]; rfl
      aux_sym_3689 := fun c d hc => inj (by rw [hF, hF, h.aux_sym_3689 c d hc])
      aux_sym_6056 := fun c φ hc => by
        by_cases hφ : AuxNs5229 p φ
        · exact inj (by rw [hH hφ, hH ((iff_of_zmod_lem_7 hc).2 hφ), h.aux_sym_6056 c φ hc hφ])
        · simp only [H₀, iff_of_zmod_lem_7 hc, hφ, dite_false]
      mean := by rw [← aux_sym_3844.aux_eq_lem_761 ι (hι Unit), hF, h.mean]
      aux_sym_2786 := by rw [← aux_iff_lem_1520 ι (hι Unit), hF, hH e₀]; exact h.aux_sym_2786
      aux_sym_4337 := by rw [← aux_sym_3844.aux_eq_lem_5471 ι (hι Unit), hF, hF, h.aux_sym_4337]
      fld_2261 := by rw [← aux_sym_3844.aux_eq_lem_5471 ι (hι Unit), hF, hH e₁, h.fld_2261]
      fld_1046 := by rw [← aux_sym_3844.aux_eq_lem_5471 ι (hι Unit), hH e₀, hH e₁, h.fld_1046]
      aux_sym_4246 := inj (by simp only [aux_sym_3844.aux_sym_1736, hF, h.aux_sym_4246])
      fld_2887 := inj (by simp only [aux_sym_3844.aux_sym_1736, hH e₀, hH e₁, hH aux_lem_10369, h.fld_2887]) }
  obtain ⟨B⟩ := aux_sym_4249.aux_sym_1256.aux_lem_29367 (mass.trans hN) X
  let Z : AuxNs857 p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.aux_eq_lem_782 hd).trans (hF d), fun φ hφ => (Z.aux_lem_632 hφ).trans (hH hφ)⟩

end aux_sym_4249.aux_sym_1256.AuxNs5986
