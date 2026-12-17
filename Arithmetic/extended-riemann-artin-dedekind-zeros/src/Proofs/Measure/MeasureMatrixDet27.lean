module
public import Proofs.General.AuxModule46
import Proofs.Submodule.SubmoduleLinIndepLinearMap9
import Proofs.Matrix.MatrixDetListEq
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
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem eventually_filter_eq_of_linear_map_lem_2 {g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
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
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem AuxNs6406.aux_eq_lem_5007 {g h : AuxNs6406 p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (aux_sym_4249.aux_sym_1256.aux_eq_lem_5007 (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem aux_eq_lem_7351 (n : ℕ) (v : auxDef_270 p) : finsuppDef_53 p n v = v n := rfl
private theorem aux_sym_5450 (g : AuxNs6406 p) (φ : AuxNs781 p) (v) : aux_decl_593 g φ v = φ (g.1.symm v) := rfl
private theorem aux_iff_lem_769 {g : AuxNs6406 p} {φ ψ : AuxNs781 p} : aux_decl_593 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [aux_sym_5450, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [aux_sym_5450, ← h, LinearEquiv.apply_symm_apply]
private theorem aux_eq_lem_16226 {g : AuxNs6406 p} {φ ψ : AuxNs781 p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    aux_decl_593 g φ = ψ :=
  aux_iff_lem_769.2 fun v => LinearMap.congr_fun (aux_eq_lem_5007 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem aux_eq_lem_3844 (g h : AuxNs6406 p) (φ : AuxNs781 p) : aux_decl_593 (g * h) φ = aux_decl_593 g (aux_decl_593 h φ) := rfl
private theorem eventually_filter_eq_zero_lem_5 (v : auxDef_270 p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem aux_ne_zero_lem_5 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem aux_sym_928 (i j : ℕ) : finsuppDef_53 p i (e p j) = if i = j then 1 else 0 := by
  rw [aux_eq_lem_7351, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem aux_lem_23404 (n : ℕ) : AuxNs5229 p (finsuppDef_53 p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [aux_sym_928]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem AuxNs5229.aux_decl_593 {φ : AuxNs781 p} (h : AuxNs5229 p φ) (g : AuxNs6406 p) : AuxNs5229 p (aux_decl_593 g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [aux_sym_5450, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [aux_sym_5450, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem AuxNs5229.smul {φ : AuxNs781 p} (h : AuxNs5229 p φ) {c : ZMod p} (hc : c ≠ 0) : AuxNs5229 p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def linearMapZmodDef : (Fin 2 → ZMod p) →ₗ[ZMod p] auxDef_270 p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def linearMapZmodDef_3 : auxDef_270 p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![finsuppDef_53 p 1, finsuppDef_53 p 0]
private theorem eq_of_zmod_lem_304 (x : Fin 2 → ZMod p) : linearMapZmodDef x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem eq_of_zmod_lem_218 (x : Fin 2 → ZMod p) : linearMapZmodDef_3 (linearMapZmodDef x) = x := by
  ext i; fin_cases i <;> simp [linearMapZmodDef_3, eq_of_zmod_lem_304]
private theorem aux_eq_zero_lem_246 {n : ℕ} (hn : 2 ≤ n) : linearMapZmodDef_3 (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [linearMapZmodDef_3, h0.symm, h1.symm]
private theorem of_zmod_lem_166 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : finsuppDef_53 p n (linearMapZmodDef x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [eq_of_zmod_lem_304, h0, h1]
private theorem aux_eq_lem_10915 (s : OnePoint (ZMod p)) : zmodDef_275 s = linearMapZmodDef (AuxNs2149.rep s) := by
  induction s using OnePoint.rec <;> simp [zmodDef_275, eq_of_zmod_lem_304]
private theorem eq_of_zmod_lem_321 (s : OnePoint (ZMod p)) (v : auxDef_270 p) :
    auxDef_13650 s v = AuxNs2149.aux_sym_245 (AuxNs2149.rep s) (linearMapZmodDef_3 v) := by
  induction s using OnePoint.rec <;> simp [auxDef_13650, AuxNs2149.aux_sym_245, linearMapZmodDef_3, aux_eq_lem_7351]
private theorem iff_of_zmod_lem_11 {s t : OnePoint (ZMod p)} : auxDef_13650 s (zmodDef_275 t) = 0 ↔ s = t := by
  rw [eq_of_zmod_lem_321, aux_eq_lem_10915, eq_of_zmod_lem_218, AuxNs2149.aux_iff_lem_569]
private theorem ne_of_zmod_lem_3 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem ne_zero_of_zmod_lem_21 (s : OnePoint (ZMod p)) : zmodDef_275 s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := ne_of_zmod_lem_3 s; exact ht (iff_of_zmod_lem_11.1 (by rw [h, map_zero]))
theorem of_zmod_lem_49 (s : OnePoint (ZMod p)) : AuxNs5229 p (auxDef_13650 s) := by
  obtain ⟨t, ht⟩ := ne_of_zmod_lem_3 s
  refine ⟨fun h => ht.symm (iff_of_zmod_lem_11.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [eq_of_zmod_lem_321, aux_eq_zero_lem_246 hn]; simp [AuxNs2149.aux_sym_245]
theorem iff_of_zmod_lem_13 {s t : OnePoint (ZMod p)} : auxDef_13650 s (zmodDef_275 t) = 0 ↔ s = t := iff_of_zmod_lem_11
theorem AuxNs6406.eventually_filter_eq_lem_18 (g : AuxNs6406 p) : ∀ᶠ n in atTop, aux_decl_593 g (finsuppDef_53 p n) = finsuppDef_53 p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => eventually_filter_eq_zero_lem_5 _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn h_step_45970
  refine aux_eq_lem_16226 fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [aux_eq_lem_7351, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), aux_sym_928]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem AuxNs6406.aux_lem_11018 {n : ℕ} (v w : Fin n → auxDef_270 p) (φ ψ : Fin n → AuxNs781 p)
    (hφ : ∀ i, AuxNs5229 p (φ i)) (hψ : ∀ i, AuxNs5229 p (ψ i))
    (h_step_5731 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_step_39040 : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_step_30256 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : AuxNs6406 p, ∀ i, g.1 (v i) = w i ∧ aux_sym_4249.aux_sym_1256.aux_decl_593 g (φ i) = ψ i := by
  obtain ⟨g, h_step_13826, h_step_45203, hfix⟩ := AuxNs2149.aux_lem_11018 v w φ ψ h_step_5731 h_step_39040 hφw h_step_30256
  have hmem : g ∈ AuxNs6406 p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨h_step_13826 i, LinearMap.ext fun x => h_step_45203 i x⟩⟩
theorem AuxNs6406.aux_lem_30523 {n : ℕ} (v : Fin n → auxDef_270 p) (φ : Fin n → AuxNs781 p)
    (hφ : ∀ i, AuxNs5229 p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : AuxNs6406 p, ∀ i : Fin n, g.1 (e p i) = v i ∧ aux_decl_593 g (finsuppDef_53 p i) = φ i := by
  have aux_sym_398 : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => eventually_filter_eq_zero_lem_5 (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 aux_sym_398
  have hδ : ∀ (a : ℕ) (i j : Fin n), finsuppDef_53 p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [aux_sym_928]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have aux_sym_8036 : ∀ a b, a ≠ b → finsuppDef_53 p a (e p b) = 0 := fun a b h => by rw [aux_sym_928, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := AuxNs6406.aux_lem_11018 (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => finsuppDef_53 p i) (fun i => finsuppDef_53 p (N + n + i)) (fun _ => aux_lem_23404 _)
    (fun _ => aux_lem_23404 _) (by simpa using hδ 0) (hδ _)
    (fun i j => aux_sym_8036 _ _ (by have := i.isLt; omega))
    (fun i j => aux_sym_8036 _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := AuxNs6406.aux_lem_11018 (fun i : Fin n => e p (N + n + i)) v
    (fun i => finsuppDef_53 p (N + n + i)) φ (fun _ => aux_lem_23404 _) hφ (hδ _) h
    (fun i j => by rw [aux_eq_lem_7351]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [aux_eq_lem_3844, (hg₁ i).2, (hg₂ i).2]
private theorem aux_lem_30862 (φ : AuxNs781 p) (N : ℕ) : ∃ ψ : AuxNs781 p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : auxDef_270 p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v aux_sym_6589 => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (aux_sym_6589 x (by omega))
theorem aux_lem_29244 {n : ℕ} (v : Fin n → auxDef_270 p) (aux_sym_6589 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → AuxNs781 p, (∀ i, AuxNs5229 p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := AuxNs2149.aux_lem_11871 v aux_sym_6589
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => eventually_filter_eq_zero_lem_5 (v j))
  choose ψ hψ using fun i => aux_lem_30862 (φ i) N
  have h_step_35907 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using h_step_35907 i i, (hψ i).1⟩, h_step_35907⟩
theorem eq_of_lin_indep_zmod_lem_6 {n : ℕ} (φ : Fin n → AuxNs781 p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → auxDef_270 p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := AuxNs2149.eq_of_lin_indep_lem_2 φ hφ
theorem AuxNs6406.matrix_zmod_ne_zero_lem {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : AuxNs6406 p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ aux_decl_593 g (finsuppDef_53 p n) = finsuppDef_53 p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (zmodDef_275 c) = r • zmodDef_275 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ aux_decl_593 g (auxDef_13650 c) = r • auxDef_13650 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := AuxNs2149.aux_lem_18095 h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := AuxNs2149.linear_map_eq_lem_37 (K := ZMod p) (inc := linearMapZmodDef) (pr := linearMapZmodDef_3)
    eq_of_zmod_lem_218
  have h_step_24615 : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, aux_eq_zero_lem_246 hn]; simp
  have hmem : ρ L ∈ AuxNs6406 p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, h_step_24615⟩
  obtain ⟨g, hg⟩ : ∃ g : AuxNs6406 p, ∀ v, g.1 v = v + linearMapZmodDef (Matrix.mulVec γ.val (linearMapZmodDef_3 v) -
      linearMapZmodDef_3 v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, linearMapZmodDef_3 (g.1 v) = Matrix.mulVec γ.val (linearMapZmodDef_3 v) := fun v => by
    rw [hg, map_add, eq_of_zmod_lem_218]; abel
  have aux_sym_6395 : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, aux_eq_zero_lem_246 hn]; simp
  · exact aux_iff_lem_769.2 fun v => by rw [hg, map_add, of_zmod_lem_166 hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := AuxNs2149.aux_ne_zero_lem_876 γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero aux_sym_6395) hr0,
      aux_iff_lem_769.2 fun v => ?_⟩
    · show g.1 (zmodDef_275 c) = r • zmodDef_275 (γ • c)
      rw [hg, aux_eq_lem_10915, eq_of_zmod_lem_218, hr, aux_eq_lem_10915, ← map_add, add_sub_cancel, map_smul]
    · have key : r * auxDef_13650 (γ • c) (g.1 v) = γ.val.det * auxDef_13650 c v := by
        rw [eq_of_zmod_lem_321, eq_of_zmod_lem_321, hpr, ← AuxNs2149.eq_of_matrix_lem_189, hr,
          AuxNs2149.aux_eq_lem_1229]
      show γ.val.det⁻¹ * r * auxDef_13650 (γ • c) (g.1 v) = auxDef_13650 c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ aux_sym_6395]
theorem zmod_finsupp_mem_of_eventually_lem (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ AuxNs6406 p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def aux_sym_4116 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : AuxNs6406 p := ⟨_, zmod_finsupp_mem_of_eventually_lem σ h⟩
theorem eventually_filter_eq_lem_16 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def primeDef_163 (p : ℕ) [Fact p.Prime] (i j : ℕ) : AuxNs6406 p := aux_sym_4116 (Equiv.swap i j) (eventually_filter_eq_lem_16 i j)
@[simp] theorem aux_eq_lem_8944 (σ h n) : (aux_sym_4116 (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem aux_eq_lem_11173 (σ h n) : aux_decl_593 (aux_sym_4116 (p := p) σ h) (finsuppDef_53 p n) = finsuppDef_53 p (σ n) :=
  aux_eq_lem_16226 fun m => by simp only [aux_eq_lem_8944, aux_sym_928, σ.injective.eq_iff]
def aux_sym_2184 (ι : ℕ ↪ ℕ) : auxDef_270 p →ₗ[ZMod p] auxDef_270 p := Finsupp.lmapDomain _ _ ι
def aux_decl_995 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) : AuxNs781 p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def auxDef_5722 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem aux_sym_8517 (n : ℕ) : auxDef_5722 n = n + 1 := rfl
private def linearMapZmodFinsuppDef (ι : ℕ ↪ ℕ) : auxDef_270 p →ₗ[ZMod p] auxDef_270 p := Finsupp.lcomapDomain ι ι.injective
private theorem aux_eq_lem_4436 (ι : ℕ ↪ ℕ) (v : auxDef_270 p) (n : ℕ) : linearMapZmodFinsuppDef ι v n = v (ι n) := rfl
private theorem aux_eq_lem_180 (ι : ℕ ↪ ℕ) (v : auxDef_270 p) : linearMapZmodFinsuppDef ι (aux_sym_2184 ι v) = v := by
  ext n; rw [aux_eq_lem_4436]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem aux_eq_zero_lem_1041 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : linearMapZmodFinsuppDef ι (e p n) = 0 := by
  ext m; rw [aux_eq_lem_4436, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem aux_eq_lem_7986 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) (v : auxDef_270 p) : aux_decl_995 ι φ v = φ (linearMapZmodFinsuppDef ι v) := rfl
private theorem aux_eq_zero_lem_123 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) {n : ℕ} (h : n ∉ Set.range ι) : aux_decl_995 ι φ (e p n) = 0
    := by rw [aux_eq_lem_7986, aux_eq_zero_lem_1041 ι h, map_zero]
private theorem aux_eq_zero_lem_1558 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : auxDef_270 p) : finsuppDef_53 p n (aux_sym_2184 ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem eventually_filter_lem_37 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem aux_eq_lem_5739 (ι : ℕ ↪ ℕ) (n) : aux_sym_2184 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem aux_eq_lem_6930 (ι : ℕ ↪ ℕ) (n) : aux_decl_995 ι (finsuppDef_53 p n) = finsuppDef_53 p (ι n) :=
  LinearMap.ext fun v => by rw [aux_eq_lem_7986, aux_eq_lem_7351, aux_eq_lem_7351, aux_eq_lem_4436]
@[simp] theorem aux_eq_lem_7573 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) (v) : aux_decl_995 ι φ (aux_sym_2184 ι v) = φ v := by
  rw [aux_eq_lem_7986, aux_eq_lem_180]
theorem aux_injective_lem_230 (ι : ℕ ↪ ℕ) : Function.Injective (aux_sym_2184 (p := p) ι) :=
  fun v w hvw => by rw [← aux_eq_lem_180 ι v, hvw, aux_eq_lem_180]
theorem AuxNs5229.aux_decl_995 {φ : AuxNs781 p} (h : AuxNs5229 p φ) (ι : ℕ ↪ ℕ) : AuxNs5229 p (aux_decl_995 ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    eventually_filter_lem_37 ι ?_ fun n hn => aux_eq_zero_lem_123 ι φ hn⟩
  · rw [← aux_eq_lem_7573 ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← aux_eq_lem_5739, aux_eq_lem_7573, hn]
theorem aux_eq_lem_2856 (ι : ℕ ↪ ℕ) : ∃ ρ : AuxNs6406 p →* AuxNs6406 p, ∀ g,
    (∀ v, (ρ g).1 (aux_sym_2184 ι v) = aux_sym_2184 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, h_step_8417⟩ := AuxNs2149.linear_map_eq_lem_37 (K := ZMod p) (inc := aux_sym_2184 (p := p) ι)
    (pr := linearMapZmodFinsuppDef ι) (aux_eq_lem_180 ι)
  have hfix : ∀ (g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [h_step_8417, aux_eq_zero_lem_1041 ι hn]; simp
  have aux_sym_10764 : ∀ (g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) v, ρ₀ g (aux_sym_2184 ι v) = aux_sym_2184 ι (g v) := fun g v => by
    rw [h_step_8417, aux_eq_lem_180, ← map_add, add_sub_cancel]
  have hmem : ∀ g : AuxNs6406 p, ρ₀ g.1 ∈ AuxNs6406 p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine eventually_filter_lem_37 ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← aux_eq_lem_5739, aux_sym_10764, hn]
  exact ⟨(ρ₀.comp (AuxNs6406 p).subtype).codRestrict (AuxNs6406 p) hmem,
    fun g => ⟨fun v => aux_sym_10764 g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def aux_sym_1669 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : AuxNs6406 p →* AuxNs6406 p := (aux_eq_lem_2856 ι).choose
theorem aux_eq_lem_6271 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) (v) : (aux_sym_1669 p ι g).1 (aux_sym_2184 ι v) = aux_sym_2184 ι (g.1 v) :=
  ((aux_eq_lem_2856 ι).choose_spec g).1 v
theorem aux_eq_lem_13919 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) {n} (h : n ∉ Set.range ι) : (aux_sym_1669 p ι g).1 (e p n) = e p n
    := ((aux_eq_lem_2856 ι).choose_spec g).2 n h
theorem aux_eq_lem_2234 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) (φ) : aux_decl_593 (aux_sym_1669 p ι g) (aux_decl_995 ι φ) = aux_decl_995 ι (aux_decl_593 g φ)
    := by
  refine aux_eq_lem_16226 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← aux_eq_lem_5739, aux_eq_lem_6271, aux_eq_lem_7573, aux_eq_lem_7573, aux_sym_5450, LinearEquiv.symm_apply_apply]
  · rw [aux_eq_lem_13919 ι g hn, aux_eq_zero_lem_123 ι _ hn, aux_eq_zero_lem_123 ι _ hn]
theorem aux_eq_lem_12940 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) {n} (h : n ∉ Set.range ι) :
    aux_decl_593 (aux_sym_1669 p ι g) (finsuppDef_53 p n) = finsuppDef_53 p n := by
  refine aux_eq_lem_16226 fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← aux_eq_lem_5739, aux_eq_lem_6271, aux_eq_zero_lem_1558 ι h, aux_eq_zero_lem_1558 ι h]
  · rw [aux_eq_lem_13919 ι g hm]
private theorem aux_eq_lem_4030 {ι : ℕ ↪ ℕ} {g h : AuxNs6406 p} (h₁ : ∀ n, h.1 (e p (ι n)) = aux_sym_2184 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : aux_sym_1669 p ι g = h := by
  refine AuxNs6406.aux_eq_lem_5007 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← aux_eq_lem_5739, aux_eq_lem_6271]
  · rw [aux_eq_lem_13919 ι g hn, h₂ n hn]
theorem aux_eq_lem_8898 (ι : ℕ ↪ ℕ) (i j) : aux_sym_1669 p ι (primeDef_163 p i j) = primeDef_163 p (ι i) (ι j) := by
  refine aux_eq_lem_4030 (fun n => ?_) fun n hn => ?_
  · rw [primeDef_163, primeDef_163, aux_eq_lem_8944, aux_eq_lem_8944, aux_eq_lem_5739, ι.injective.swap_apply]
  · rw [primeDef_163, aux_eq_lem_8944, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem aux_iff_lem_1196 {n : ℕ} : n ∉ Set.range auxDef_5722 ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [aux_sym_8517]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [aux_sym_8517] at hk; omega
private theorem aux_eq_lem_7975 {v : auxDef_270 p} (h : finsuppDef_53 p 0 v = 0) : aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 v) = v := by
  ext n; rcases n with _ | k
  · show finsuppDef_53 p 0 (aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 v)) = finsuppDef_53 p 0 v
    rw [aux_eq_zero_lem_1558 auxDef_5722 (aux_iff_lem_1196.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective auxDef_5722.injective _ k
theorem aux_eq_lem_11691 (g : AuxNs6406 p) (h : g.1 (e p 0) = e p 0) (h' : aux_decl_593 g (finsuppDef_53 p 0) = finsuppDef_53
    p 0) :
    ∃ g', aux_sym_1669 p auxDef_5722 g' = g := by
  have hk : ∀ v, finsuppDef_53 p 0 (g.1 v) = finsuppDef_53 p 0 v := aux_iff_lem_769.1 h'
  have hk' : ∀ v, finsuppDef_53 p 0 (g.1.symm v) = finsuppDef_53 p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range auxDef_5722 := aux_iff_lem_1196.2 rfl
  have aux_sym_10764 : ∀ v, aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 (g.1 (aux_sym_2184 auxDef_5722 v))) = g.1 (aux_sym_2184 auxDef_5722 v) := fun v =>
    aux_eq_lem_7975 (by rw [hk, aux_eq_zero_lem_1558 auxDef_5722 h0])
  have h_step_46294 : ∀ v, aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 (g.1.symm (aux_sym_2184 auxDef_5722 v))) = g.1.symm (aux_sym_2184 auxDef_5722 v) := fun v =>
    aux_eq_lem_7975 (by rw [hk', aux_eq_zero_lem_1558 auxDef_5722 h0])
  let L : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p := LinearEquiv.ofLinearMap
    (linearMapZmodFinsuppDef auxDef_5722 ∘ₗ g.1.toLinearMap ∘ₗ aux_sym_2184 auxDef_5722) (linearMapZmodFinsuppDef auxDef_5722 ∘ₗ g.1.symm.toLinearMap ∘ₗ aux_sym_2184 auxDef_5722)
    (LinearMap.ext fun v => by
      simp [h_step_46294, aux_eq_lem_180])
    (LinearMap.ext fun v => by
      simp [aux_sym_10764, aux_eq_lem_180])
  have hmem : L ∈ AuxNs6406 p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show linearMapZmodFinsuppDef auxDef_5722 (g.1 (aux_sym_2184 auxDef_5722 (e p n))) = e p n
    rw [aux_eq_lem_5739, aux_sym_8517, hn, ← aux_sym_8517, ← aux_eq_lem_5739, aux_eq_lem_180]
  refine ⟨⟨L, hmem⟩, aux_eq_lem_4030 (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (auxDef_5722 n)) = aux_sym_2184 auxDef_5722 (linearMapZmodFinsuppDef auxDef_5722 (g.1 (aux_sym_2184 auxDef_5722 (e p n)))); rw [aux_sym_10764, aux_eq_lem_5739]
  · rw [aux_iff_lem_1196.1 hn]; exact h
private theorem aux_lem_25296 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h_step_32905⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, eventually_filter_eq_lem_16 (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases aux_sym_7472 : i < n
      · rw [h_step_32905 i aux_sym_7472]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← h_step_32905 i aux_sym_7472]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem aux_sym_458 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem aux_eq_lem_4818 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : auxDef_270 p}
    (aux_sym_6589 : ∀ m ≥ n, v m = 0) : (aux_sym_4116 σ hfin).1 v = aux_sym_2184 ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (aux_sym_6589 m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, aux_eq_lem_8944, aux_eq_lem_5739, hσ m (hsupp m hm)]
theorem aux_lem_14989 (ι : ℕ ↪ ℕ) : ∃ c : ℕ → AuxNs6406 p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = aux_sym_2184 ι v) ∧
    (∀ φ, AuxNs5229 p φ → ∀ᶠ n in atTop, aux_decl_593 (c n) φ = aux_decl_995 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = aux_sym_1669 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ aux_decl_593 (c n) (finsuppDef_53 p (f n)) = finsuppDef_53 p m := by
  choose σ h_step_50237 hσ using aux_lem_25296 ι
  have hinv : ∀ n x, (aux_sym_4116 (p := p) (σ n) (h_step_50237 n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (aux_sym_4116 (σ n) (h_step_50237 n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, aux_eq_lem_8944, Equiv.apply_symm_apply]
  have h_step_54295 : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => aux_sym_4116 (σ n) (h_step_50237 n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_filter_eq_zero_lem_5 v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => aux_eq_lem_4818 (h_step_50237 n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => aux_eq_lem_16226 fun m => ?_⟩; rw [aux_eq_lem_8944]
    by_cases hm : m < n
    · rw [hσ n m hm, ← aux_eq_lem_5739, aux_eq_lem_7573]
    · rcases aux_sym_458 (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [aux_eq_zero_lem_123 ι φ h, hN m (by omega)]
      · rw [h, ← aux_eq_lem_5739, aux_eq_lem_7573, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => eventually_filter_eq_zero_lem_5 (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (aux_eq_lem_4030 (fun m => ?_) fun m hm => ?_).symm
    · show (aux_sym_4116 (σ n) (h_step_50237 n)).1 (g.1 ((aux_sym_4116 (σ n) (h_step_50237 n))⁻¹.1 (e p (ι m)))) =
        aux_sym_2184 ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [h_step_54295 n m hm]; exact aux_eq_lem_4818 (h_step_50237 n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), aux_eq_lem_8944, Equiv.apply_symm_apply, hN m (by omega),
            aux_eq_lem_5739]
    · show (aux_sym_4116 (σ n) (h_step_50237 n)).1 (g.1 ((aux_sym_4116 (σ n) (h_step_50237 n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), aux_eq_lem_8944, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [aux_eq_lem_8944, Equiv.apply_symm_apply]
    · rw [aux_eq_lem_11173, Equiv.apply_symm_apply]
def zmodFinsuppDef_2 (u : auxDef_270 p) : AuxNs781 p := Finsupp.linearCombination (ZMod p) u
private theorem aux_eq_lem_8584 (u : auxDef_270 p) (n : ℕ) : zmodFinsuppDef_2 u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem aux_injective_lem_398 : Function.Injective (zmodFinsuppDef_2 (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [aux_eq_lem_8584, aux_eq_lem_8584] at this
private theorem aux_eq_zero_lem_1191 : zmodFinsuppDef_2 (0 : auxDef_270 p) = 0 := aux_eq_lem_5007 fun n => by simp [aux_eq_lem_8584]
private theorem of_eventually_filter_lem_48 {φ : AuxNs781 p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, zmodFinsuppDef_2 u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), aux_eq_lem_5007 fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [aux_eq_lem_8584]; rfl
theorem aux_eq_lem_14331 (φ : AuxNs781 p) : ∃ u : auxDef_270 p, AuxNs5229 p φ → zmodFinsuppDef_2 u = φ := by
  by_cases h : AuxNs5229 p φ
  · obtain ⟨u, hu⟩ := of_eventually_filter_lem_48 h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def auxDef_8764 (φ : AuxNs781 p) : auxDef_270 p := (aux_eq_lem_14331 φ).choose
theorem aux_eq_lem_8875 {φ : AuxNs781 p} (h : AuxNs5229 p φ) : zmodFinsuppDef_2 (auxDef_8764 φ) = φ :=
  (aux_eq_lem_14331 φ).choose_spec h
theorem aux_lem_29642 {u : auxDef_270 p} (h : u ≠ 0) : AuxNs5229 p (zmodFinsuppDef_2 u) := by
  refine ⟨fun h0 => h (aux_injective_lem_398 (h0.trans aux_eq_zero_lem_1191.symm)), ?_⟩
  exact (eventually_filter_eq_zero_lem_5 u).mono fun n hn => by rw [aux_eq_lem_8584, hn]
theorem aux_eq_lem_6922 {u : auxDef_270 p} (h : u ≠ 0) : auxDef_8764 (zmodFinsuppDef_2 u) = u :=
  aux_injective_lem_398 (aux_eq_lem_8875 (aux_lem_29642 h))
theorem aux_ne_zero_lem_516 {φ : AuxNs781 p} (h : AuxNs5229 p φ) : auxDef_8764 φ ≠ 0 :=
  fun h0 => h.1 (by rw [← aux_eq_lem_8875 h, h0, aux_eq_zero_lem_1191])
theorem aux_eq_lem_5412 (u v : auxDef_270 p) : zmodFinsuppDef_2 (u + v) = zmodFinsuppDef_2 u + zmodFinsuppDef_2 v :=
  aux_eq_lem_5007 fun n => by
    rw [LinearMap.add_apply, aux_eq_lem_8584, aux_eq_lem_8584, aux_eq_lem_8584, Finsupp.add_apply]
theorem eq_of_zmod_lem_305 (c : ZMod p) (u : auxDef_270 p) : zmodFinsuppDef_2 (c • u) = c • zmodFinsuppDef_2 u :=
  aux_eq_lem_5007 fun n => by
    rw [LinearMap.smul_apply, aux_eq_lem_8584, aux_eq_lem_8584, Finsupp.smul_apply]
@[simp] theorem aux_eq_lem_14017 (n) : zmodFinsuppDef_2 (e p n) = finsuppDef_53 p n :=
  aux_eq_lem_5007 fun m => by rw [aux_eq_lem_8584, aux_sym_928, e, Finsupp.single_apply]
private def linearMapZmodDef_4 : auxDef_270 p →ₗ[ZMod p] AuxNs781 p where
  toFun := zmodFinsuppDef_2
  map_add' := aux_eq_lem_5412
  map_smul' := eq_of_zmod_lem_305
theorem aux_eq_lem_4185 (u v : auxDef_270 p) : zmodFinsuppDef_2 u v = zmodFinsuppDef_2 v u := by
  refine LinearMap.congr_fun
    (aux_eq_lem_5007 (f := zmodFinsuppDef_2 u) (g := LinearMap.applyₗ u ∘ₗ linearMapZmodDef_4) fun n => ?_) v
  rw [aux_eq_lem_8584]; show u n = zmodFinsuppDef_2 (e p n) u; rw [aux_eq_lem_14017, aux_eq_lem_7351]
@[simp] theorem aux_eq_lem_10245 (n) : auxDef_8764 (finsuppDef_53 p n) = e p n := by
  rw [← aux_eq_lem_14017, aux_eq_lem_6922 (aux_ne_zero_lem_5 n)]
theorem aux_eq_lem_3908 (ι : ℕ ↪ ℕ) (u : auxDef_270 p) : zmodFinsuppDef_2 (aux_sym_2184 ι u) = aux_decl_995 ι (zmodFinsuppDef_2 u) := by
  refine aux_eq_lem_5007 fun m => ?_; rw [aux_eq_lem_8584]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← aux_eq_lem_5739, aux_eq_lem_7573, aux_eq_lem_8584]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [aux_eq_zero_lem_123 ι _ hm]; exact aux_eq_zero_lem_1558 ι hm u
private theorem linear_map_zmod_eq_lem (g : AuxNs6406 p) :
    ∃ T : auxDef_270 p →ₗ[ZMod p] auxDef_270 p, ∀ v, zmodFinsuppDef_2 (T v) = aux_decl_593 g (zmodFinsuppDef_2 v) := by
  let T : auxDef_270 p →ₗ[ZMod p] auxDef_270 p :=
    Finsupp.linearCombination (ZMod p) fun n => auxDef_8764 (aux_decl_593 g (finsuppDef_53 p n))
  have key : linearMapZmodDef_4 ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ linearMapZmodDef_4 := aux_eq_lem_5007 fun n => by
    show zmodFinsuppDef_2 (T (e p n)) = aux_decl_593 g (zmodFinsuppDef_2 (e p n))
    have hT : T (e p n) = auxDef_8764 (aux_decl_593 g (finsuppDef_53 p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, aux_eq_lem_8875 ((aux_lem_23404 n).aux_decl_593 g), aux_eq_lem_14017]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem aux_lem_24844 : ∃ τ : AuxNs6406 p →* AuxNs6406 p, ∀ g u, aux_decl_593 (τ g) (zmodFinsuppDef_2 u) = zmodFinsuppDef_2 (g.1 u) := by
  choose T hT using fun g : AuxNs6406 p => linear_map_zmod_eq_lem g
  have h_step_13983 : ∀ g v w, zmodFinsuppDef_2 v = aux_decl_593 g (zmodFinsuppDef_2 w) → T g w = v := fun g v w h =>
    aux_injective_lem_398 ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    h_step_13983 _ _ _ (by rw [hT, hT, aux_eq_lem_3844])
  have aux_sym_3753 : ∀ v, T 1 v = v := fun v => h_step_13983 1 v v (LinearMap.ext fun _ => rfl)
  let E : AuxNs6406 p → (auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, aux_sym_3753, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, aux_sym_3753, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ AuxNs6406 p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [AuxNs6406.eventually_filter_eq_lem_18 g] with n hn
    exact h_step_13983 _ _ _ (by rw [aux_eq_lem_14017, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => aux_sym_3753 v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => aux_iff_lem_769.2 fun w => ?_⟩
  show zmodFinsuppDef_2 (g.1 u) (T g w) = zmodFinsuppDef_2 u w
  rw [aux_eq_lem_4185, hT, aux_sym_5450, LinearEquiv.symm_apply_apply, aux_eq_lem_4185]
def aux_sym_358 (p : ℕ) [Fact p.Prime] : AuxNs6406 p →* AuxNs6406 p := aux_lem_24844.choose
theorem aux_eq_lem_4827 (g : AuxNs6406 p) (u) : aux_decl_593 (aux_sym_358 p g) (zmodFinsuppDef_2 u) = zmodFinsuppDef_2 (g.1 u) :=
  aux_lem_24844.choose_spec g u
private theorem aux_eq_lem_14779 (g : AuxNs6406 p) (v) : zmodFinsuppDef_2 ((aux_sym_358 p g).1 v) = aux_decl_593 g (zmodFinsuppDef_2 v) := by
  refine LinearMap.ext fun w => ?_; have := aux_iff_lem_769.1 (aux_eq_lem_4827 g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [aux_eq_lem_4185, this, aux_eq_lem_4185, aux_sym_5450]
private theorem aux_eq_lem_10292 {g h : AuxNs6406 p} (H : ∀ n, aux_decl_593 g (finsuppDef_53 p n) = zmodFinsuppDef_2 (h.1 (e p n))) : aux_sym_358 p
    g = h := by
  refine AuxNs6406.aux_eq_lem_5007 fun n => aux_injective_lem_398 ?_; rw [aux_eq_lem_14779, aux_eq_lem_14017, H]
theorem aux_eq_lem_14519 (g : AuxNs6406 p) : aux_sym_358 p (aux_sym_358 p g) = g := aux_eq_lem_10292 fun n => by rw [← aux_eq_lem_14017, aux_eq_lem_4827]
theorem aux_eq_lem_10393 (g : AuxNs6406 p) {φ} (h : AuxNs5229 p φ) : (aux_sym_358 p g).1 (auxDef_8764 φ) = auxDef_8764 (aux_decl_593 g φ) :=
  aux_injective_lem_398 (by rw [aux_eq_lem_14779, aux_eq_lem_8875 h, aux_eq_lem_8875 (h.aux_decl_593 g)])
theorem aux_eq_lem_12387 (ι : ℕ ↪ ℕ) (g : AuxNs6406 p) : aux_sym_358 p (aux_sym_1669 p ι g) = aux_sym_1669 p ι (aux_sym_358 p g) := by
  refine aux_eq_lem_10292 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← aux_eq_lem_6930, aux_eq_lem_2234, ← aux_eq_lem_5739, aux_eq_lem_6271, aux_eq_lem_3908, aux_eq_lem_14779, aux_eq_lem_14017]
  · rw [aux_eq_lem_12940 ι g hn, aux_eq_lem_13919 ι _ hn, aux_eq_lem_14017]
end aux_sym_4249.aux_sym_1256
