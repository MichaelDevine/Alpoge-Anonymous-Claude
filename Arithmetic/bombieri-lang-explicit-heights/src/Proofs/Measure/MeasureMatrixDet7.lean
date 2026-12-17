module

public import Proofs.General.AuxModule46
import Proofs.Submodule.SubmoduleLinIndepLinearMap3
import Proofs.Matrix.MatrixDetEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable (p : ℕ) [Fact p.Prime]
abbrev auxDef_270 := ℕ →₀ ZMod p
abbrev AuxNs781 := Module.Dual (ZMod p) (auxDef_270 p)
def e (n : ℕ) : auxDef_270 p := Finsupp.single n 1
def finsuppDef_53 (n : ℕ) : AuxNs781 p := Finsupp.lapply n
theorem eventually_filter_eq_of_linear_map_lem {g h : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem eventually_filter_eq_of_linear_map_lem_2 {g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def AuxNs6406 : Subgroup (auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_filter_eq_of_linear_map_lem p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := eventually_filter_eq_of_linear_map_lem_2 p
def AuxNs5229 (φ : AuxNs781 p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev aux_decl_593 (g : AuxNs6406 p) (φ : AuxNs781 p) : AuxNs781 p := φ ∘ₗ g.1.symm.toLinearMap
def zmodDef_275 : OnePoint (ZMod p) → auxDef_270 p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def auxDef_13650 : OnePoint (ZMod p) → AuxNs781 p
  | OnePoint.infty => finsuppDef_53 p 0
  | (s : ZMod p) => s • finsuppDef_53 p 0 - finsuppDef_53 p 1

private theorem aux_eq_lem_5007 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : auxDef_270 p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem AuxNs6406.aux_eq_lem_5007 {g h : AuxNs6406 p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (aux_sym_4249.aux_sym_1256.aux_eq_lem_5007 H))

private theorem aux_eq_lem_7351 (n : ℕ) (v : auxDef_270 p) : finsuppDef_53 p n v = v n := rfl

private theorem aux_sym_5450 (g : AuxNs6406 p) (φ : AuxNs781 p) (v : auxDef_270 p) : aux_decl_593 g φ v = φ (g.1.symm v) := rfl

private theorem aux_iff_lem_769 {g : AuxNs6406 p} {φ ψ : AuxNs781 p} : aux_decl_593 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [aux_sym_5450, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [aux_sym_5450, ← h, LinearEquiv.apply_symm_apply]

private theorem aux_eq_lem_16226 {g : AuxNs6406 p} {φ ψ : AuxNs781 p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    aux_decl_593 g φ = ψ :=
  aux_iff_lem_769.2 (LinearMap.congr_fun (aux_eq_lem_5007 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem aux_eq_lem_3844 (g h : AuxNs6406 p) (φ : AuxNs781 p) : aux_decl_593 (g * h) φ = aux_decl_593 g (aux_decl_593 h φ) := rfl

private theorem eventually_filter_eq_zero_lem_5 (v : auxDef_270 p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem aux_ne_zero_lem_5 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem aux_sym_928 (i j : ℕ) : finsuppDef_53 p i (e p j) = if i = j then 1 else 0 := by
  simp [finsuppDef_53, e, Finsupp.single_apply, eq_comm]
theorem aux_lem_23404 (n : ℕ) : AuxNs5229 p (finsuppDef_53 p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem AuxNs5229.aux_decl_593 {φ : AuxNs781 p} (h : AuxNs5229 p φ) (g : AuxNs6406 p) : AuxNs5229 p (aux_decl_593 g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (aux_iff_lem_769.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, eventually_filter_eq_of_linear_map_lem_2 p g.2] with n h₁ h₂
  rw [aux_sym_5450, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem AuxNs5229.smul {φ : AuxNs781 p} (h : AuxNs5229 p φ) {c : ZMod p} (hc : c ≠ 0) : AuxNs5229 p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def linearMapZmodDef : (Fin 2 → ZMod p) →ₗ[ZMod p] auxDef_270 p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def linearMapZmodDef_3 : auxDef_270 p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![finsuppDef_53 p 1, finsuppDef_53 p 0]

private theorem eq_of_zmod_lem_304 (x : Fin 2 → ZMod p) : linearMapZmodDef x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem eq_of_zmod_lem_218 (x : Fin 2 → ZMod p) : linearMapZmodDef_3 (linearMapZmodDef x) = x := by
  ext i
  fin_cases i <;> simp [linearMapZmodDef_3, eq_of_zmod_lem_304]

private theorem aux_eq_zero_lem_246 {n : ℕ} (hn : 2 ≤ n) : linearMapZmodDef_3 (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [linearMapZmodDef_3] <;> omega

private theorem of_zmod_lem_166 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : finsuppDef_53 p n (linearMapZmodDef x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [eq_of_zmod_lem_304, h₀, h₁]

private theorem aux_eq_lem_10915 (s : OnePoint (ZMod p)) : zmodDef_275 s = linearMapZmodDef (AuxNs2149.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [eq_of_zmod_lem_304]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [eq_of_zmod_lem_304]

private theorem eq_of_zmod_lem_321 (s : OnePoint (ZMod p)) (v : auxDef_270 p) :
    auxDef_13650 s v = AuxNs2149.aux_sym_245 (AuxNs2149.rep s) (linearMapZmodDef_3 v) := by
  induction s using OnePoint.rec
  · change finsuppDef_53 p 0 v = _
    simp [linearMapZmodDef_3, AuxNs2149.aux_sym_245]
  · rename_i s
    change (s • finsuppDef_53 p 0 - finsuppDef_53 p 1) v = _
    simp [linearMapZmodDef_3, AuxNs2149.aux_sym_245]

private theorem iff_of_zmod_lem_11 {s t : OnePoint (ZMod p)} : auxDef_13650 s (zmodDef_275 t) = 0 ↔ s = t := by
  rw [eq_of_zmod_lem_321, aux_eq_lem_10915, eq_of_zmod_lem_218, AuxNs2149.aux_iff_lem_569]

private theorem ne_of_zmod_lem_3 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem ne_zero_of_zmod_lem_21 (s : OnePoint (ZMod p)) : zmodDef_275 s ≠ 0 := by
  obtain ⟨t, ht⟩ := ne_of_zmod_lem_3 s
  exact fun h => ht (iff_of_zmod_lem_11.1 (by rw [h, map_zero]))
theorem of_zmod_lem_49 (s : OnePoint (ZMod p)) : AuxNs5229 p (auxDef_13650 s) := by
  obtain ⟨t, ht⟩ := ne_of_zmod_lem_3 s
  refine ⟨fun h => ht (iff_of_zmod_lem_11.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [eq_of_zmod_lem_321, aux_eq_zero_lem_246 hn, AuxNs2149.aux_sym_245]
theorem iff_of_zmod_lem_13 {s t : OnePoint (ZMod p)} : auxDef_13650 s (zmodDef_275 t) = 0 ↔ s = t := iff_of_zmod_lem_11
theorem AuxNs6406.eventually_filter_eq_lem_18 (g : AuxNs6406 p) : ∀ᶠ n in atTop, aux_decl_593 g (finsuppDef_53 p n) = finsuppDef_53 p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => eventually_filter_eq_zero_lem_5 _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_step_45970
  refine aux_eq_lem_16226 fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [aux_eq_lem_7351, hn i (Finset.mem_range.2 hi), aux_sym_928, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem AuxNs6406.aux_lem_11018 {n : ℕ} (v w : Fin n → auxDef_270 p) (φ ψ : Fin n → AuxNs781 p)
    (hφ : ∀ i, AuxNs5229 p (φ i)) (hψ : ∀ i, AuxNs5229 p (ψ i))
    (h_step_5731 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_step_39040 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_step_30256 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : AuxNs6406 p, ∀ i, g.1 (v i) = w i ∧ aux_sym_4249.aux_sym_1256.aux_decl_593 g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := AuxNs2149.aux_lem_11018 v w φ ψ h_step_5731 h_step_39040 hφw h_step_30256
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem AuxNs6406.aux_lem_30523 {n : ℕ} (v : Fin n → auxDef_270 p) (φ : Fin n → AuxNs781 p) (hφ : ∀ i, AuxNs5229 p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : AuxNs6406 p, ∀ i : Fin n, g.1 (e p i) = v i ∧ aux_decl_593 g (finsuppDef_53 p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => eventually_filter_eq_zero_lem_5 (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have h_step_54295 : ∀ i j : Fin n, finsuppDef_53 p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := AuxNs6406.aux_lem_11018 (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => finsuppDef_53 p i) (fun i => finsuppDef_53 p (N + i)) (fun i => aux_lem_23404 _) (fun i => aux_lem_23404 _)
    (fun i j => by simp [Fin.ext_iff]) h_step_54295
    (fun i j => by rw [aux_sym_928, ite_eq_right (by omega)]) (fun i j => by rw [aux_sym_928, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := AuxNs6406.aux_lem_11018 (fun i : Fin n => e p (N + i)) v (fun i => finsuppDef_53 p (N + i)) φ
    (fun i => aux_lem_23404 _) hφ h_step_54295 h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [aux_eq_lem_3844, (hg₁ i).2, (hg₂ i).2]

private theorem aux_lem_30862 (φ : AuxNs781 p) (N : ℕ) : ∃ ψ : AuxNs781 p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : auxDef_270 p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v aux_sym_6589 => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := aux_eq_lem_5007 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (aux_sym_6589 n h)), ← hφ]

theorem aux_lem_29244 {n : ℕ} (v : Fin n → auxDef_270 p) (aux_sym_6589 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → AuxNs781 p, (∀ i, AuxNs5229 p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := AuxNs2149.aux_lem_11871 v aux_sym_6589
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_filter_eq_zero_lem_5 (v i))
  choose ψ hfin hψ using fun i => aux_lem_30862 (φ i) N
  have h_step_35907 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using h_step_35907 i i, hfin i⟩, h_step_35907⟩
theorem eq_of_lin_indep_zmod_lem_6 {n : ℕ} (φ : Fin n → AuxNs781 p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → auxDef_270 p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := AuxNs2149.eq_of_lin_indep_lem_2 φ hφ
theorem AuxNs6406.matrix_zmod_ne_zero_lem {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : AuxNs6406 p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ aux_decl_593 g (finsuppDef_53 p n) = finsuppDef_53 p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (zmodDef_275 c) = r • zmodDef_275 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ aux_decl_593 g (auxDef_13650 c) = r • auxDef_13650 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := AuxNs2149.aux_lem_18095 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := AuxNs2149.linear_map_eq_lem_37 (eq_of_zmod_lem_218 (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + linearMapZmodDef (γ.val.mulVec (linearMapZmodDef_3 v) - linearMapZmodDef_3 v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, aux_eq_zero_lem_246 hn]
  have hpr : ∀ v, linearMapZmodDef_3 (ρ A v) = γ.val.mulVec (linearMapZmodDef_3 v) := fun v => by
    rw [hA, map_add, eq_of_zmod_lem_218, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, aux_iff_lem_769.2 fun v => ?_⟩, fun c => ?_⟩
  · change finsuppDef_53 p n (ρ A v) = _
    rw [hA, map_add, of_zmod_lem_166 hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := AuxNs2149.aux_ne_zero_lem_876 γ c
  have aux_sym_6395 : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr aux_sym_6395, aux_iff_lem_769.2 fun v => ?_⟩
  · change ρ A (zmodDef_275 c) = r • zmodDef_275 (γ • c)
    rw [hA, aux_eq_lem_10915, aux_eq_lem_10915, eq_of_zmod_lem_218, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * auxDef_13650 (γ • c) (ρ A v) = _
    have := AuxNs2149.eq_of_matrix_lem_189 γ.val (AuxNs2149.rep c) (linearMapZmodDef_3 v)
    rw [hγ, AuxNs2149.aux_eq_lem_1229] at this
    rw [eq_of_zmod_lem_321, eq_of_zmod_lem_321, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ aux_sym_6395]

theorem zmod_finsupp_mem_of_eventually_lem (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ AuxNs6406 p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def aux_sym_4116 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : AuxNs6406 p := ⟨_, zmod_finsupp_mem_of_eventually_lem σ h⟩
theorem eventually_filter_eq_lem_16 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def primeDef_163 (p : ℕ) [Fact p.Prime] (i j : ℕ) : AuxNs6406 p := aux_sym_4116 (Equiv.swap i j) (eventually_filter_eq_lem_16 i j)
@[simp] theorem aux_eq_lem_8944 (σ h n) : (aux_sym_4116 (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [aux_sym_4116, e]
@[simp] theorem aux_eq_lem_11173 (σ h n) : aux_decl_593 (aux_sym_4116 (p := p) σ h) (finsuppDef_53 p n) = finsuppDef_53 p (σ n) :=
  aux_eq_lem_16226 fun m => by simp

def aux_sym_2184 (ι : ℕ ↪ ℕ) : auxDef_270 p →ₗ[ZMod p] auxDef_270 p := Finsupp.lmapDomain _ _ ι
def aux_decl_995 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) : AuxNs781 p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def auxDef_5722 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem aux_sym_8517 (n : ℕ) : auxDef_5722 n = n + 1 := rfl
private def linearMapZmodFinsuppDef (ι : ℕ ↪ ℕ) : auxDef_270 p →ₗ[ZMod p] auxDef_270 p := Finsupp.lcomapDomain ι ι.injective

private theorem aux_eq_lem_4436 (ι : ℕ ↪ ℕ) (v : auxDef_270 p) (n : ℕ) : linearMapZmodFinsuppDef ι v n = v (ι n) := rfl

private theorem aux_eq_lem_180 (ι : ℕ ↪ ℕ) (v : auxDef_270 p) : linearMapZmodFinsuppDef ι (aux_sym_2184 ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem aux_eq_zero_lem_1041 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : linearMapZmodFinsuppDef ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem aux_eq_lem_7986 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) (v : auxDef_270 p) : aux_decl_995 ι φ v = φ (linearMapZmodFinsuppDef ι v) := rfl

private theorem aux_eq_zero_lem_123 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) {n : ℕ} (h : n ∉ Set.range ι) : aux_decl_995 ι φ (e p n) = 0 := by
  rw [aux_eq_lem_7986, aux_eq_zero_lem_1041 ι h, map_zero]

private theorem aux_eq_zero_lem_1558 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : auxDef_270 p) : finsuppDef_53 p n (aux_sym_2184 ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem eventually_filter_lem_37 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem aux_eq_lem_5739 (ι : ℕ ↪ ℕ) (n) : aux_sym_2184 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem aux_eq_lem_6930 (ι : ℕ ↪ ℕ) (n) : aux_decl_995 ι (finsuppDef_53 p n) = finsuppDef_53 p (ι n) :=
  LinearMap.ext fun v => aux_eq_lem_4436 ι v n
@[simp] theorem aux_eq_lem_7573 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) (v) : aux_decl_995 ι φ (aux_sym_2184 ι v) = φ v := by
  rw [aux_eq_lem_7986, aux_eq_lem_180]
theorem aux_injective_lem_230 (ι : ℕ ↪ ℕ) : Function.Injective (aux_sym_2184 (p := p) ι) :=
  Function.LeftInverse.injective (aux_eq_lem_180 ι)
theorem AuxNs5229.aux_decl_995 {φ : AuxNs781 p} (h : AuxNs5229 p φ) (ι : ℕ ↪ ℕ) : AuxNs5229 p (aux_decl_995 ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), eventually_filter_lem_37 ι ?_ fun n hn => aux_eq_zero_lem_123 ι φ hn⟩
  · rw [← aux_eq_lem_7573 ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← aux_eq_lem_5739, aux_eq_lem_7573, hn]
theorem aux_eq_lem_2856 (ι : ℕ ↪ ℕ) : ∃ ρ : AuxNs6406 p →* AuxNs6406 p, ∀ g,
    (∀ v, (ρ g).1 (aux_sym_2184 ι v) = aux_sym_2184 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := AuxNs2149.linear_map_eq_lem_37 (aux_eq_lem_180 (p := p) ι)
  have aux_sym_10764 : ∀ g v, ρ g (aux_sym_2184 ι v) = aux_sym_2184 ι (g v) := fun g v => by
    rw [hρ, aux_eq_lem_180, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, aux_eq_zero_lem_1041 ι hn]
  have hmem : ∀ g : AuxNs6406 p, ρ g.1 ∈ AuxNs6406 p := fun g => by
    refine eventually_filter_lem_37 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← aux_eq_lem_5739, aux_sym_10764, hn]
  exact ⟨(ρ.comp (AuxNs6406 p).subtype).codRestrict _ hmem, fun g => ⟨aux_sym_10764 g.1, hout g.1⟩⟩
def aux_sym_1669 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : AuxNs6406 p →* AuxNs6406 p := (aux_eq_lem_2856 ι).choose
theorem aux_eq_lem_6271 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) (v) : (aux_sym_1669 p ι g).1 (aux_sym_2184 ι v) = aux_sym_2184 ι (g.1 v) :=
  ((aux_eq_lem_2856 ι).choose_spec g).1 v
theorem aux_eq_lem_13919 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) {n} (h : n ∉ Set.range ι) : (aux_sym_1669 p ι g).1 (e p n) = e p n :=
  ((aux_eq_lem_2856 ι).choose_spec g).2 n h
theorem aux_eq_lem_2234 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) (φ) : aux_decl_593 (aux_sym_1669 p ι g) (aux_decl_995 ι φ) = aux_decl_995 ι (aux_decl_593 g φ) := by
  refine aux_eq_lem_16226 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← aux_eq_lem_5739, aux_eq_lem_6271, aux_eq_lem_7573, aux_eq_lem_7573, aux_sym_5450, LinearEquiv.symm_apply_apply]
  · rw [aux_eq_lem_13919 ι g h, aux_eq_zero_lem_123 ι _ h, aux_eq_zero_lem_123 ι _ h]
theorem aux_eq_lem_12940 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) {n} (h : n ∉ Set.range ι) :
    aux_decl_593 (aux_sym_1669 p ι g) (finsuppDef_53 p n) = finsuppDef_53 p n := by
  refine aux_eq_lem_16226 fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← aux_eq_lem_5739, aux_eq_lem_6271, aux_eq_zero_lem_1558 ι h, aux_eq_zero_lem_1558 ι h]
  · rw [aux_eq_lem_13919 ι g hm]
private theorem aux_eq_lem_4030 {ι : ℕ ↪ ℕ} {g h : AuxNs6406 p} (h₁ : ∀ n, h.1 (e p (ι n)) = aux_sym_2184 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : aux_sym_1669 p ι g = h := by
  refine AuxNs6406.aux_eq_lem_5007 fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← aux_eq_lem_5739, aux_eq_lem_6271]
  · rw [h₂ n hn, aux_eq_lem_13919 ι g hn]
theorem aux_eq_lem_8898 (ι : ℕ ↪ ℕ) (i j) : aux_sym_1669 p ι (primeDef_163 p i j) = primeDef_163 p (ι i) (ι j) := by
  refine aux_eq_lem_4030 (fun n => ?_) fun n hn => ?_
  · rw [primeDef_163, primeDef_163, aux_eq_lem_8944, aux_eq_lem_8944, aux_eq_lem_5739, ι.injective.swap_apply]
  · rw [primeDef_163, aux_eq_lem_8944, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem aux_iff_lem_1196 {n : ℕ} : n ∉ Set.range auxDef_5722 ↔ n = 0 := by
  cases n <;> simp

private theorem aux_eq_lem_7975 {v : auxDef_270 p} (h : finsuppDef_53 p 0 v = 0) : aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 v) = v := by
  ext n
  cases n with
  | zero => exact (aux_eq_zero_lem_1558 auxDef_5722 (aux_iff_lem_1196.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (aux_eq_lem_180 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 v)) n

theorem aux_eq_lem_11691 (g : AuxNs6406 p) (h : g.1 (e p 0) = e p 0) (h' : aux_decl_593 g (finsuppDef_53 p 0) = finsuppDef_53 p 0) :
    ∃ g', aux_sym_1669 p auxDef_5722 g' = g := by
  have h0 : ∀ v, finsuppDef_53 p 0 (aux_sym_2184 auxDef_5722 v) = 0 := aux_eq_zero_lem_1558 auxDef_5722 (aux_iff_lem_1196.2 rfl)
  have hg : ∀ v, aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 (g.1 (aux_sym_2184 auxDef_5722 v))) = g.1 (aux_sym_2184 auxDef_5722 v) := fun v =>
    aux_eq_lem_7975 ((aux_iff_lem_769.1 h' _).trans (h0 v))
  have hg' : ∀ v, aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 (g.1.symm (aux_sym_2184 auxDef_5722 v))) = g.1.symm (aux_sym_2184 auxDef_5722 v) := fun v =>
    aux_eq_lem_7975 ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p := LinearEquiv.ofLinearMap (linearMapZmodFinsuppDef auxDef_5722 ∘ₗ g.1.toLinearMap ∘ₗ aux_sym_2184 auxDef_5722)
    (linearMapZmodFinsuppDef auxDef_5722 ∘ₗ g.1.symm.toLinearMap ∘ₗ aux_sym_2184 auxDef_5722)
    (LinearMap.ext fun v => by simp [hg', aux_eq_lem_180]) (LinearMap.ext fun v => by simp [hg, aux_eq_lem_180])
  have hA : ∀ v, aux_sym_2184 auxDef_5722 (A v) = g.1 (aux_sym_2184 auxDef_5722 v) := hg
  refine ⟨⟨A, ?_⟩, aux_eq_lem_4030 (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact aux_injective_lem_230 auxDef_5722 (by rw [hA, aux_eq_lem_5739, aux_sym_8517, hn])
  · rw [← aux_eq_lem_5739, ← hA]
  · rw [aux_iff_lem_1196.1 hn, h]

private theorem aux_lem_25296 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, eventually_filter_eq_lem_16 (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem aux_sym_458 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem aux_eq_lem_4818 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : auxDef_270 p}
    (aux_sym_6589 : ∀ m ≥ n, v m = 0) : (aux_sym_4116 σ hfin).1 v = aux_sym_2184 ι v := by
  have h : (aux_sym_4116 (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    aux_eq_lem_5007 fun m => (aux_eq_lem_8944 σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (aux_sym_6589 m hnm)

theorem aux_lem_14989 (ι : ℕ ↪ ℕ) : ∃ c : ℕ → AuxNs6406 p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = aux_sym_2184 ι v) ∧
    (∀ φ, AuxNs5229 p φ → ∀ᶠ n in atTop, aux_decl_593 (c n) φ = aux_decl_995 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = aux_sym_1669 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ aux_decl_593 (c n) (finsuppDef_53 p (f n)) = finsuppDef_53 p m := by
  choose σ hfin hσ using aux_lem_25296 ι
  refine ⟨fun n => aux_sym_4116 (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (eventually_filter_eq_zero_lem_5 v)] with n hn
    exact aux_eq_lem_4818 (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine aux_eq_lem_16226 fun k => ?_
    rw [aux_eq_lem_8944]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← aux_eq_lem_5739, aux_eq_lem_7573]
    rcases aux_sym_458 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [aux_eq_zero_lem_123 ι φ h, hn k hk]
    · rw [h, ← aux_eq_lem_5739, aux_eq_lem_7573, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (eventually_filter_eq_zero_lem_5 _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_step_45970
    rw [mul_inv_eq_iff_eq_mul]
    refine AuxNs6406.aux_eq_lem_5007 fun k => ?_
    change (aux_sym_4116 (σ n) (hfin n)).1 (g.1 (e p k)) = (aux_sym_1669 p ι g).1 ((aux_sym_4116 (σ n) (hfin n)).1 (e p k))
    rw [aux_eq_lem_8944]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← aux_eq_lem_5739, aux_eq_lem_6271]
      rcases lt_or_ge k N with h_step_47642 | h_step_47642
      · exact aux_eq_lem_4818 (hfin n) (hσ n) (hn k (Finset.mem_range.2 h_step_47642))
      · rw [hN k h_step_47642, aux_eq_lem_8944, aux_eq_lem_5739, hσ n k hk]
    rw [hN k (h_step_45970.trans hk), aux_eq_lem_8944]
    rcases aux_sym_458 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [aux_eq_lem_13919 ι g h]
    · rw [h, ← aux_eq_lem_5739, aux_eq_lem_6271, hN j (h_step_45970.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def zmodFinsuppDef_2 (u : auxDef_270 p) : AuxNs781 p := Finsupp.linearCombination (ZMod p) u

private theorem aux_eq_lem_8584 (u : auxDef_270 p) (n : ℕ) : zmodFinsuppDef_2 u (e p n) = u n := by simp [zmodFinsuppDef_2, e]

private theorem aux_injective_lem_398 : Function.Injective (zmodFinsuppDef_2 (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← aux_eq_lem_8584, h, aux_eq_lem_8584]

private theorem aux_eq_zero_lem_1191 : zmodFinsuppDef_2 (0 : auxDef_270 p) = 0 := aux_eq_lem_5007 fun n => aux_eq_lem_8584 0 n

private theorem of_eventually_filter_lem_48 {φ : AuxNs781 p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, zmodFinsuppDef_2 u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, aux_eq_lem_5007 fun n => aux_eq_lem_8584 _ n⟩

theorem aux_eq_lem_14331 (φ : AuxNs781 p) : ∃ u : auxDef_270 p, AuxNs5229 p φ → zmodFinsuppDef_2 u = φ := by
  by_cases h : AuxNs5229 p φ
  · exact (of_eventually_filter_lem_48 h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def auxDef_8764 (φ : AuxNs781 p) : auxDef_270 p := (aux_eq_lem_14331 φ).choose
theorem aux_eq_lem_8875 {φ : AuxNs781 p} (h : AuxNs5229 p φ) : zmodFinsuppDef_2 (auxDef_8764 φ) = φ := (aux_eq_lem_14331 φ).choose_spec h
theorem aux_lem_29642 {u : auxDef_270 p} (h : u ≠ 0) : AuxNs5229 p (zmodFinsuppDef_2 u) :=
  ⟨fun h₀ => h (aux_injective_lem_398 (h₀.trans aux_eq_zero_lem_1191.symm)),
    (eventually_filter_eq_zero_lem_5 u).mono fun n hn => (aux_eq_lem_8584 u n).trans hn⟩
theorem aux_eq_lem_6922 {u : auxDef_270 p} (h : u ≠ 0) : auxDef_8764 (zmodFinsuppDef_2 u) = u :=
  aux_injective_lem_398 (aux_eq_lem_8875 (aux_lem_29642 h))
theorem aux_ne_zero_lem_516 {φ : AuxNs781 p} (h : AuxNs5229 p φ) : auxDef_8764 φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← aux_eq_lem_8875 h, h₀, aux_eq_zero_lem_1191])
theorem aux_eq_lem_5412 (u v : auxDef_270 p) : zmodFinsuppDef_2 (u + v) = zmodFinsuppDef_2 u + zmodFinsuppDef_2 v :=
  aux_eq_lem_5007 fun n => by simp [aux_eq_lem_8584]
theorem eq_of_zmod_lem_305 (c : ZMod p) (u : auxDef_270 p) : zmodFinsuppDef_2 (c • u) = c • zmodFinsuppDef_2 u :=
  aux_eq_lem_5007 fun n => by simp [aux_eq_lem_8584]
@[simp] theorem aux_eq_lem_14017 (n) : zmodFinsuppDef_2 (e p n) = finsuppDef_53 p n :=
  aux_eq_lem_5007 fun m => by rw [aux_eq_lem_8584, ← aux_eq_lem_7351, aux_sym_928, aux_sym_928, if_congr eq_comm rfl rfl]

private def linearMapZmodDef_4 : auxDef_270 p →ₗ[ZMod p] AuxNs781 p where
  toFun := zmodFinsuppDef_2
  map_add' := aux_eq_lem_5412
  map_smul' := eq_of_zmod_lem_305

theorem aux_eq_lem_4185 (u v : auxDef_270 p) : zmodFinsuppDef_2 u v = zmodFinsuppDef_2 v u := by
  have h : linearMapZmodDef_4.flip v = zmodFinsuppDef_2 v := aux_eq_lem_5007 fun n => by
    change zmodFinsuppDef_2 (e p n) v = _
    rw [aux_eq_lem_14017, aux_eq_lem_8584, aux_eq_lem_7351]
  exact LinearMap.congr_fun h u
@[simp] theorem aux_eq_lem_10245 (n) : auxDef_8764 (finsuppDef_53 p n) = e p n := by
  rw [← aux_eq_lem_14017, aux_eq_lem_6922 (aux_ne_zero_lem_5 n)]
theorem aux_eq_lem_3908 (ι : ℕ ↪ ℕ) (u : auxDef_270 p) : zmodFinsuppDef_2 (aux_sym_2184 ι u) = aux_decl_995 ι (zmodFinsuppDef_2 u) := by
  refine aux_eq_lem_5007 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [aux_eq_lem_8584, ← aux_eq_lem_4436, aux_eq_lem_180, ← aux_eq_lem_5739, aux_eq_lem_7573, aux_eq_lem_8584]
  · rw [aux_eq_lem_8584, aux_eq_zero_lem_123 ι _ h, ← aux_eq_lem_7351, aux_eq_zero_lem_1558 ι h]

private theorem linear_map_zmod_eq_lem (g : AuxNs6406 p) :
    ∃ T : auxDef_270 p →ₗ[ZMod p] auxDef_270 p, ∀ v, zmodFinsuppDef_2 (T v) = aux_decl_593 g (zmodFinsuppDef_2 v) := by
  choose t ht using fun n => of_eventually_filter_lem_48 ((aux_lem_23404 (p := p) n).aux_decl_593 g).2
  have h : linearMapZmodDef_4 ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ linearMapZmodDef_4 :=
    aux_eq_lem_5007 fun n => by
      change zmodFinsuppDef_2 (Finsupp.linearCombination (ZMod p) t (e p n)) = aux_decl_593 g (zmodFinsuppDef_2 (e p n))
      rw [aux_eq_lem_14017, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem aux_lem_24844 : ∃ τ : AuxNs6406 p →* AuxNs6406 p, ∀ g u, aux_decl_593 (τ g) (zmodFinsuppDef_2 u) = zmodFinsuppDef_2 (g.1 u) := by
  choose T hT using linear_map_zmod_eq_lem (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    aux_injective_lem_398 (by rw [hT, hT, hT, aux_eq_lem_3844])
  have aux_sym_3753 : ∀ v, T 1 v = v := fun v => aux_injective_lem_398 (hT 1 v)
  let E : AuxNs6406 p → (auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact aux_sym_3753 v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact aux_sym_3753 v))
  have hmem : ∀ g, E g ∈ AuxNs6406 p := fun g => by
    filter_upwards [AuxNs6406.eventually_filter_eq_lem_18 g] with n hn
    exact aux_injective_lem_398 ((hT g _).trans (by rw [aux_eq_lem_14017, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => aux_iff_lem_769.2 fun v => ?_⟩
  change zmodFinsuppDef_2 (g.1 u) (T g v) = zmodFinsuppDef_2 u v
  rw [aux_eq_lem_4185, hT, aux_sym_5450, LinearEquiv.symm_apply_apply, aux_eq_lem_4185]
def aux_sym_358 (p : ℕ) [Fact p.Prime] : AuxNs6406 p →* AuxNs6406 p := aux_lem_24844.choose
theorem aux_eq_lem_4827 (g : AuxNs6406 p) (u) : aux_decl_593 (aux_sym_358 p g) (zmodFinsuppDef_2 u) = zmodFinsuppDef_2 (g.1 u) := aux_lem_24844.choose_spec g u

private theorem aux_eq_lem_14779 (g : AuxNs6406 p) (v : auxDef_270 p) : zmodFinsuppDef_2 ((aux_sym_358 p g).1 v) = aux_decl_593 g (zmodFinsuppDef_2 v) := by
  refine (aux_iff_lem_769.2 fun u => ?_).symm
  rw [aux_eq_lem_4185, aux_iff_lem_769.1 (aux_eq_lem_4827 g u), aux_eq_lem_4185]

private theorem aux_eq_lem_10292 {g h : AuxNs6406 p} (H : ∀ n, aux_decl_593 g (finsuppDef_53 p n) = zmodFinsuppDef_2 (h.1 (e p n))) : aux_sym_358 p g = h :=
  AuxNs6406.aux_eq_lem_5007 fun n => aux_injective_lem_398 (by rw [aux_eq_lem_14779, aux_eq_lem_14017, H])

theorem aux_eq_lem_14519 (g : AuxNs6406 p) : aux_sym_358 p (aux_sym_358 p g) = g := aux_eq_lem_10292 fun n => by rw [← aux_eq_lem_14017, aux_eq_lem_4827]
theorem aux_eq_lem_10393 (g : AuxNs6406 p) {φ} (h : AuxNs5229 p φ) : (aux_sym_358 p g).1 (auxDef_8764 φ) = auxDef_8764 (aux_decl_593 g φ) :=
  aux_injective_lem_398 (by rw [aux_eq_lem_14779, aux_eq_lem_8875 h, aux_eq_lem_8875 (h.aux_decl_593 g)])
theorem aux_eq_lem_12387 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) : aux_sym_358 p (aux_sym_1669 p ι g) = aux_sym_1669 p ι (aux_sym_358 p g) := by
  refine aux_eq_lem_10292 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← aux_eq_lem_5739, aux_eq_lem_6271, aux_eq_lem_3908, aux_eq_lem_14779, aux_eq_lem_14017, ← aux_eq_lem_2234, aux_eq_lem_6930]
  · rw [aux_eq_lem_12940 ι g h, aux_eq_lem_13919 ι _ h, aux_eq_lem_14017]

end aux_sym_4249.aux_sym_1256
