import Proofs.Norm.NormMod2
import Proofs.Scheme.SchemeMvpolySubmoduleEq2
import Proofs.Scheme.SchemeMvpolyPolyEq
import Proofs.Matrix.MatrixDetFinrankExists
import Proofs.MvPolynomial.MvpolyMatrixComplex32

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_9078.AuxNs20.D

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.AuxNs667 aux_sym_2662.AuxNs667.SchemeMvpolyNs2 aux_sym_2662.AuxNs667.SchemeMvpolyNs

def complexDef_275 (M : AuxNs400) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.AuxStruct77 m d₀ p ∧ aux_sym_9078.AuxNs20.Germ (M.aux_sym_3505 m) d₀ p

def AuxNs1625 (M : AuxNs400) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) : Prop :=
  aux_sym_7508 S (fun m x => M.AuxStruct77 m (g m x) x.1 ∧ ¬ complexDef_275 M m x.1)

structure MvpolyComplexEvalStruct (M : AuxNs400) : Prop where
  aux_sym_8734 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.aux_sym_3505 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.AuxStruct77 m d ζ → M.AuxStruct77 m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (aux_sym_6010 d') (M.R l m ζ) = 0) → M.AuxStruct77 m d' ζ

structure MvpolyFinrankSubmoduleStruct {M : AuxNs400} (aux_sym_2504 : AuxNs223 M) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (aux_sym_2504.emb m) (S m : Set (X M.K 0))
  base : Base T (aux_sym_2504.aux_sym_8053 S)
  fld_811 : ∀ i, complexDef_440 T (aux_sym_2504.aux_sym_8053 S) (aux_sym_2504.f i)
  fld_662 : ∀ i, aux_sym_7508 (aux_sym_2504.aux_sym_8053 S) (fun m x => aux_sym_2504.f i m x = 0)
  mvpoly_eval_fld_2 : ∀ e, ∃ i, ∀ m x, aux_sym_2504.f i m x = MvPolynomial.eval (aux_sym_2504.aux_sym_3966 m x) (Pm e m)
  fld_887 : ∀ m, ∀ x ∈ S m, aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) = aux_sym_6010 (g m x)
  fld_2360 : ∀ m, ∀ x ∈ S m, aux_sym_2504.zeta m (aux_sym_2504.emb m x) = x.1
  fld_936 : Function.Injective aux_sym_2504.eg
  fld_787 : ∀ m x (e : M.ι), aux_sym_2504.aux_sym_3966 m x e = (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (aux_sym_2504.eg e)
  linear_map_complex_fld : ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin M.K → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x) ∧ ∀ x, ‖aux_sym_1056 x‖ ≤ T m ^ C * ‖x‖
  aux_sym_7816 : ∀ m x, x.2 = fun i => ∑ j, ((aux_sym_2504.aux_sym_3340 i j : ℚ) : ℂ) * aux_sym_2504.zeta m x j
  aux_sym_9886 : aux_sym_2504.ℓ + Module.finrank ℚ Λ = M.K
  sum_fld_8 : ∀ κ : Fin aux_sym_2504.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • aux_sym_2504.aux_sym_3340 i) ∉ Λ
  fld_2504 : aux_sym_2504.aux_sym_4054 ≤ aux_sym_2504.ℓ
  eventually_fld_2 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.aux_sym_8053 S m, ∀ x' ∈ aux_sym_2504.aux_sym_8053 S m, aux_sym_2504.h m x = aux_sym_2504.h m x'
  encode : ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ aux_sym_2504.aux_sym_8053 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, aux_sym_2504.f i m x = 0) →
    aux_sym_2504.h m x = aux_sym_2504.h m x₀ → M.aux_sym_3505 m (aux_sym_2504.aux_sym_3966 m x) (aux_sym_2504.zeta m x)
  aux_sym_2534 : ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ aux_sym_2504.aux_sym_8053 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, aux_sym_2504.f i m x = 0) →
    aux_sym_2504.h m x = aux_sym_2504.h m x₀ → aux_sym_2504.aux_sym_3966 m x = aux_sym_2504.aux_sym_3966 m x₀ → aux_sym_2504.zeta m x = aux_sym_2504.zeta m x₀ → x = x₀

def auxDef_9597 (M : AuxNs400) (T : ℕ → ℝ) : Prop :=
  ∀ (S : AuxNs274 M.K 0) (g : AuxNs2351 M), aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S → aux_sym_2662.GL.auxDef_7164 T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, aux_sym_7508 S (fun m x => MvPolynomial.eval (aux_sym_6010 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : AuxNs274 M.K 0) (aux_sym_2504 : AuxNs223 M), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ MvpolyFinrankSubmoduleStruct aux_sym_2504 T S' g (aux_sym_2662.GL.Loc T S) Pm

def mvpolySubmoduleComplexDef_7 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm →
    (aux_sym_6058 T S → aux_sym_6058 T (aux_sym_2504.aux_sym_8053 S)) ∧
    (∀ (k : ℕ) (h_step_42819 : Fin k → M.ι), aux_sym_7508 (aux_sym_2504.aux_sym_8053 S) (complexDef_378 T (aux_sym_2504.eg ∘ h_step_42819))) ∧
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      AuxNs3941 (aux_sym_2504.pull S S') S ∧ aux_sym_6058 T (aux_sym_2504.pull S S')

def mvpolySubmoduleComplexDef_4 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm → ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → auxDef_2642 T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ aux_sym_2662.GL.Loc T (aux_sym_2504.pull S S')

def aux_sym_9010 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M),
    aux_sym_2662.GL.aux_sym_4230 T → MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm → ∀ (k : ℕ) (h_step_42819 : Fin k → M.ι), Function.Injective h_step_42819 →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) →
    (∃ Dg : ℕ, ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (aux_sym_2504.eg (h_step_42819 i))) G = 0) →
    auxDef_7677 (aux_sym_2504.pull S S') g (Finset.univ.image h_step_42819)

def aux_sym_2249 : Prop :=
  ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M), MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm →
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, M.AuxStruct77 m (g m x) x.1 → ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AnalyticAt ℂ y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2504.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![aux_sym_2504.aux_sym_3966 m (y s) e, aux_sym_2504.aux_sym_3966 m (y s) e'] H = 0) →
      complexDef_275 M m x.1

def aux_sym_10071 : Prop :=
  aux_sym_2249 → ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M) (k : ℕ) (h_step_42819 : Fin k → M.ι),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm → mvpolyComplexEventuallyDef_7 S g Pm (Finset.univ.image h_step_42819) →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      aux_sym_7508 S' (aux_sym_2662.GL.linearMapComplexAnalyticDef_2 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819)) → False

def aux_sym_1732 : Prop :=
  aux_sym_2662.B.mvpolyComplexFinsetDef_10 → aux_sym_2249 → tendstoEventuallyFilterDef → ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (aux_sym_2504 : AuxNs223 M) (k : ℕ)
    (h_step_42819 : Fin k → M.ι) (δ : ℕ), MvpolyComplexEvalStruct M → 1 ≤ k → Function.Injective h_step_42819 → aux_sym_2662.GL.aux_sym_4230 T →
    AuxNs1625 M S g → MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm → mvpolyComplexEventuallyDef_7 S g Pm (Finset.univ.image h_step_42819) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      aux_sym_7508 S' (aux_sym_2662.GL.linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819)) →
      ∃ (S'' : AuxNs274 M.K 0) (g' : AuxNs2351 M), AuxNs3941 S'' (aux_sym_2504.pull S S') ∧ aux_sym_6058 T S'' ∧
        AuxNs1625 M S'' g' ∧ eventuallyDef_9 S'' g'

def mvpolyComplexFinsetDef_7 : Prop :=
  tendstoEventuallyFilterDef → ∀ (M : AuxNs400) (T : ℕ → ℝ) (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (k : ℕ) (aux_sym_9461 : Finset M.ι),
    aux_sym_2662.GL.aux_sym_4230 T → AuxNs1625 M S g → aux_sym_6058 T S → finsetCardDef_87 S g k → aux_sym_9461.card = k →
    ∃ S' : AuxNs274 M.K 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ (auxDef_7677 S' g aux_sym_9461 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, aux_sym_7508 S' (fun m x => MvPolynomial.eval (aux_sym_6010 (g m x)) (Pm e m) = 0)) ∧
        mvpolyComplexEventuallyDef_7 S' g Pm aux_sym_9461)

section frame

variable {M : AuxNs400} {T : ℕ → ℝ} {S : AuxNs274 M.K 0} {g : AuxNs2351 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {aux_sym_2504 : AuxNs223 M}

theorem card_eq_lem_57 (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) (m : ℕ) : (aux_sym_2504.aux_sym_8053 S m).card = (S m).card := by
  classical
  unfold AuxNs223.aux_sym_8053
  convert Finset.card_image_of_injOn (hF.inj m)

theorem complex_eq_lem_480 (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    aux_sym_6010 (g m x) e = (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (aux_sym_2504.emb m x).1 (aux_sym_2504.eg e) := by
  rw [← hF.fld_887 m x hx]
  exact hF.fld_787 m _ e

theorem complex_sum_eq_lem_59 (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin aux_sym_2504.ℓ) :
    (aux_sym_2504.emb m x).2 i = ∑ j, ((aux_sym_2504.aux_sym_3340 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.aux_sym_7816 m (aux_sym_2504.emb m x), hF.fld_2360 m x hx]

end frame

theorem aux_lem_6646 : mvpolySubmoduleComplexDef_7 := by
  intro M T S g Λ Pm aux_sym_2504 hT hF
  refine ⟨fun hB => ?_, fun k h_step_42819 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (aux_iff_lem_1444.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_eq_lem_57 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := aux_iff_lem_1061.mp hy
    intro i
    refine ⟨g m x (h_step_42819 i) - aux_sym_2504.aux_sym_6713 m (h_step_42819 i), ?_⟩
    have h1 := complex_eq_lem_480 hF hx (h_step_42819 i)
    have h2 : aux_sym_6010 (g m x) (h_step_42819 i) = ((g m x (h_step_42819 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_lem_290 hS' m

theorem aux_lem_32015 : mvpolySubmoduleComplexDef_4 := by
  intro M T S g Λ Pm aux_sym_2504 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • aux_sym_2504.aux_sym_3340 i, hF.sum_fld_8 κ hκ, ?_⟩
  rw [eventually_sum_iff_lem_2]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, h_step_2869⟩ := aux_iff_lem_1444.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (aux_sym_2504.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • aux_sym_2504.aux_sym_3340 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [complex_sum_eq_lem_59 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ h_step_2869
  rw [e1, complex_sum_eq_lem_77] at h3
  exact h3.trans (log_le_lem_125 (hT.2 m) hη)

theorem aux_lem_3267 : aux_sym_9010 := by
  intro M T S g Λ Pm aux_sym_2504 hT hF k h_step_42819 aux_sym_5952 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_step_41509, h_step_43943, h_step_7652⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_step_42819 i) - MvPolynomial.C ((aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_step_42819 i) - ((aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h_step_41509
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_step_42819
      (fun i => ((aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [mvpoly_eval_of_complex_lem_10, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, aux_sym_5952.extend_apply, hcan]
  · intro v aux_sym_6589
    have h1 := MvPolynomial.vars_bind₁ σ G aux_sym_6589
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvpoly_complex_subset_lem_2 (h_step_42819 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvpoly_le_of_complex_lem σ (fun i => mvpoly_complex_le_lem_8 _ _ _) G).trans h_step_43943
  · intro x hx
    obtain ⟨hxS, h_step_2869⟩ := aux_iff_lem_1444.mp hx
    rw [mvpoly_eval_of_complex_lem_10, ← h_step_7652 _ h_step_2869]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, complex_eq_lem_480 hF hxS, hcan]

theorem aux_lem_8663 : aux_sym_2249 := by
  intro M T S g Λ Pm aux_sym_2504 hF
  obtain ⟨C, hz⟩ := hF.linear_map_complex_fld
  filter_upwards [hF.encode, hz] with m h_step_14687 h_step_9658
  obtain ⟨h_step_3633, aux_sym_1056, hζ, -⟩ := h_step_9658
  intro x hx hgd y hy hy0 aux_sym_398 hnc hH
  have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => aux_sym_2504.aux_sym_3966 m (y s), fun s => aux_sym_2504.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => aux_sym_2504.aux_sym_3966 m (y s) e) = fun s =>
        (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (aux_sym_2504.eg e) :=
      funext fun s => hF.fld_787 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_lem_76 _ hy))
  · have e1 : (fun s => aux_sym_2504.zeta m (y s)) = fun s => h_step_3633 + aux_sym_1056 (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (complex_analytic_of_linear_map_lem_9 aux_sym_1056 hy)
  · show aux_sym_2504.zeta m (y 0) = x.1
    rw [hy0, hF.fld_2360 m x hx]
  · show aux_sym_2504.aux_sym_3966 m (y 0) = aux_sym_6010 (g m x)
    rw [hy0, hF.fld_887 m x hx]
  · filter_upwards [ht.eventually (h_step_14687 _ hx'), aux_sym_398] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : AuxNs400} {T : ℕ → ℝ} {S : AuxNs274 M.K 0} {g : AuxNs2351 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {aux_sym_2504 : AuxNs223 M}

theorem complex_analytic_lem_103 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm)
    (m : ℕ) {u : W → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => aux_sym_2504.aux_sym_3966 m (u s) e) w := by
  have aux_sym_2758 : (fun s => aux_sym_2504.aux_sym_3966 m (u s) e) =
      fun s => (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (aux_sym_2504.eg e) :=
    funext fun s => hF.fld_787 m _ e
  rw [aux_sym_2758]
  exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_of_norm_lem_8 _ hu))

theorem complex_eventually_eq_zero_lem (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) :
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, ContinuousAt y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
        aux_sym_2504.aux_sym_3966 m (y s) = aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) ∧ aux_sym_2504.zeta m (y s) = aux_sym_2504.zeta m (aux_sym_2504.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = aux_sym_2504.emb m x := by
  filter_upwards [hF.aux_sym_2534] with m hm
  intro x hx y hy hy0 aux_sym_398
  have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := by
    unfold AuxNs223.aux_sym_8053
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), aux_sym_398] with s hs1 aux_sym_4074
  exact hs1 aux_sym_4074.1 aux_sym_4074.2.1 aux_sym_4074.2.2.1 aux_sym_4074.2.2.2

theorem mvpoly_complex_ne_zero_of_finset_lem (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_42819 : Fin k → M.ι) (hinj : Function.Injective h_step_42819) (y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ)
    (v : Fin k → ℂ)
    (h_step_31420 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_42819 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_42819) ∧
      MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, aux_sym_2504.aux_sym_3966 m (y s) e] P = 0 := by
  classical
  set aux_sym_9461 := Finset.univ.image h_step_42819 with h_step_35628
  set c := aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) with hc
  have hcx : c = aux_sym_6010 (g m x) := by rw [hc, hF.fld_887 m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_step_42819 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_step_42819 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_step_42819 i' = h_step_42819 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have aux_sym_5952 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ aux_sym_9461, aux_sym_2504.aux_sym_3966 m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_step_31420] with s hs
    intro e' aux_sym_7719
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_7719
    rw [hc, hF.fld_787, hF.fld_787, hs.2 i, hβ]
    ring
  by_cases he : e ∈ aux_sym_9461
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [aux_sym_5952] with s hs
      simp [hs e he]
  · obtain ⟨h_step_11800, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [mvpoly_aeval_of_complex_lem_4, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← mvpoly_poly_eq_lem_59, h1, Polynomial.coeff_zero]
    · filter_upwards [h_step_31420, aux_sym_5952] with s hs hJs
      rw [mvpoly_aeval_of_complex_lem_2]
      obtain ⟨i0, aux_sym_8999⟩ := hF.mvpoly_eval_fld_2 e
      rw [← hs.1 i0, aux_sym_8999]
      apply mvpoly_eval_eq_of_complex_lem_3
      intro e' aux_sym_7719
      rcases Finset.mem_insert.1 (h_step_11800 aux_sym_7719) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem complex_eventually_eq_of_mvpoly_lem (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_42819 : Fin k → M.ι) (hinj : Function.Injective h_step_42819) (Θ : (Fin k → ℂ) → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_step_23845 : Θ 0 = aux_sym_2504.emb m x)
    (h_step_17337 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, aux_sym_2504.f i m (Θ v) = 0) ∧
      aux_sym_2504.h m (Θ v) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
      ∀ i, (Θ v).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_42819 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_42819) ∧
      MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0)
    (h_step_17658 : ∃ (h_step_3633 : Fin M.K → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x)
    (h_step_21335 : ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AnalyticAt ℂ y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2504.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![aux_sym_2504.aux_sym_3966 m (y s) e, aux_sym_2504.aux_sym_3966 m (y s) e'] H = 0) →
      complexDef_275 M m x.1)
    (hnA : ¬ complexDef_275 M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), aux_sym_2504.zeta m (Θ v) = x.1 := by
  obtain ⟨h_step_3633, aux_sym_1056, hζ⟩ := h_step_17658
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_step_17337)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), aux_sym_2504.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, aux_sym_6589, aux_sym_6080⟩ := hex
  let y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs aux_sym_6589 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = aux_sym_2504.emb m x := by simp [y, h_step_23845]
  have aux_sym_8385 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_step_31420 := aux_sym_8385.eventually h_step_17337
  have h_step_20301 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_step_21335 y (hyA 0 h_step_20301) hy0 (h_step_31420.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro aux_sym_1439
    have h_step_19002 : AnalyticOnNhd ℂ (fun s => aux_sym_2504.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => aux_sym_2504.zeta m (y s)) = fun s => h_step_3633 + aux_sym_1056 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (complex_analytic_of_linear_map_lem_2 aux_sym_1056 (hyA s hs))
    have h_step_12015 := h_step_19002.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h_step_20301 aux_sym_1439
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply aux_sym_6080
    have := h_step_12015 h1
    simpa [y] using this
  · intro e e'
    have h_step_47089 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + s * v i := by
      filter_upwards [h_step_31420] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := mvpoly_complex_ne_zero_of_finset_lem hF m x hx k h_step_42819 hinj y v h_step_47089 hLc e
    obtain ⟨Q, hQ, hQe⟩ := mvpoly_complex_ne_zero_of_finset_lem hF m x hx k h_step_42819 hinj y v h_step_47089 hLc e'
    exact mvpoly_complex_ne_zero_of_analytic_lem (complex_analytic_lem_103 hF m (hyA 0 h_step_20301) e) (complex_analytic_lem_103 hF m (hyA 0 h_step_20301) e') hP hQ hPe hQe

theorem mvpoly_complex_eq_zero_of_analytic_lem (hM : MvpolyComplexEvalStruct M) (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_step_42819 : Fin k → M.ι) (hinj : Function.Injective h_step_42819) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_step_23845 : Θ 0 = aux_sym_2504.emb m x)
    (h_step_17337 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, aux_sym_2504.f i m (Θ v) = 0) ∧
      aux_sym_2504.h m (Θ v) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
      ∀ i, (Θ v).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i)
    (aux_sym_1439 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), aux_sym_2504.zeta m (Θ v) = x.1)
    (h_step_14687 : ∀ᶠ x'' in 𝓝 (aux_sym_2504.emb m x), (∀ i, aux_sym_2504.f i m x'' = 0) →
      aux_sym_2504.h m x'' = aux_sym_2504.h m (aux_sym_2504.emb m x) → M.aux_sym_3505 m (aux_sym_2504.aux_sym_3966 m x'') (aux_sym_2504.zeta m x'')) :
    (mvpolyIdealComplexDef_9 (fun v => aux_sym_2504.aux_sym_3966 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_2504.aux_sym_3966 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_step_42819 →
      F ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_2504.aux_sym_3966 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_2504.aux_sym_3966 m (Θ v)) 0) ∧
    (∀ F ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_2504.aux_sym_3966 m (Θ v)) 0,
      MvPolynomial.eval (aux_sym_6010 (g m x)) F = 0) := by
  refine ⟨of_complex_analytic_lem_9 fun e => complex_analytic_lem_103 hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, aux_sym_8999⟩ := hF.mvpoly_eval_fld_2 e
    rw [mvpoly_eventually_iff_of_complex_lem]
    filter_upwards [h_step_17337] with v aux_sym_6589
    show MvPolynomial.eval (aux_sym_2504.aux_sym_3966 m (Θ v)) (Pm e m) = 0
    rw [← aux_sym_8999]
    exact aux_sym_6589.1 i0
  · intro F h_step_33782 h_step_6425
    refine eq_zero_of_mvpoly_complex_lem_19 hTm hinj (fun e => (aux_sym_2504.aux_sym_6713 m e : ℂ)) (fun e => (aux_sym_2504.emb m x).1 (aux_sym_2504.eg e))
      ?_ h_step_33782 h_step_6425
    filter_upwards [h_step_17337] with v aux_sym_6589
    intro i
    show aux_sym_2504.aux_sym_3966 m (Θ v) (h_step_42819 i) = (aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i)
    rw [hF.fld_787, aux_sym_6589.2.2 i]
  · intro l
    rw [mvpoly_eventually_iff_of_complex_lem]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
      rw [← h_step_23845]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_step_17337, aux_sym_1439, ht.eventually h_step_14687] with v aux_sym_6589 hz hA
    have hR := hM.aux_sym_8734 m _ _ (hA aux_sym_6589.1 aux_sym_6589.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_step_6425
    have h0 : MvPolynomial.eval (aux_sym_2504.aux_sym_3966 m (Θ 0)) F = 0 := (mvpoly_eventually_iff_of_complex_lem.1 h_step_6425).self_of_nhds
    rw [h_step_23845, hF.fld_887 m x hx] at h0
    exact h0

end frame

theorem aux_lem_9296 : aux_sym_10071 := by
  intro aux_sym_4670 M T S g Λ Pm aux_sym_2504 k h_step_42819 hT h_step_46734 hF hLc S' hS' aux_sym_9862 h_step_9502
  set aux_sym_9461 := Finset.univ.image h_step_42819 with h_step_35628
  have h_step_7040 : ∀ᶠ m in aux_sym_10496, ∀ j : M.ι, j ∉ aux_sym_9461 → ((Pm j m).vars ⊆ insert j aux_sym_9461 ∧
      ∀ x ∈ S m, MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ aux_sym_9461
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := aux_sym_9862
  obtain ⟨m, h1, h2, h3, h4, h5, aux_sym_10106⟩ := ((aux_sym_4670 M T S g Λ Pm aux_sym_2504 hF).and (h_step_46734.and (h_step_7040.and
    (h_step_9502.and (hcard.and (complex_eventually_eq_zero_lem hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h_step_23790 := hS' m hx'
  unfold AuxNs223.aux_sym_8053 at h_step_23790
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h_step_23790
  obtain ⟨y, hyA, hy0, h_step_33282, h_step_31420⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) with hc
  have hcx : c = aux_sym_6010 (g m x) := by rw [hc, hF.fld_887 m x hx]
  have h_step_10731 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ aux_sym_9461, aux_sym_2504.aux_sym_3966 m (y u) e = c e := by
    filter_upwards [h_step_31420] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.fld_787, hF.fld_787]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_step_1308 : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_2504.aux_sym_3966 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ aux_sym_9461
    · exact h_step_10731.mono fun u hu => hu e he
    · obtain ⟨h_step_11800, hlc⟩ := h3 e he
      have h_step_15077 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with h_step_49587
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_step_15077
        rw [← hcx, ← mvpoly_poly_eq_lem_59, ← h_step_49587, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => aux_sym_2504.aux_sym_3966 m (y u) e) 0 := by
        have : (fun u => aux_sym_2504.aux_sym_3966 m (y u) e) =
            fun u => (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (aux_sym_2504.eg e) :=
          funext fun u => hF.fld_787 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have aux_sym_5102 : ∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_2504.aux_sym_3966 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_step_31420, h_step_10731] with u hu aux_sym_5952
        obtain ⟨i0, aux_sym_8999⟩ := hF.mvpoly_eval_fld_2 e
        have h0 : MvPolynomial.eval (aux_sym_2504.aux_sym_3966 m (y u)) (Pm e m) = 0 := by
          rw [← aux_sym_8999]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, h_step_49587, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply mvpoly_eval_eq_of_complex_lem_3
        intro i hi
        rcases Finset.mem_insert.1 (h_step_11800 hi) with h | h
        · subst h
          simp
        · by_cases h_step_15621 : i = e
          · subst h_step_15621
            simp
          · simp only [if_neg h_step_15621, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (aux_sym_5952 i h).symm
      have := complex_eventually_eq_of_continuous_lem_2 hφc (Polynomial.finite_setOfPred_isRoot hQ) aux_sym_5102
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have aux_sym_8786 : ∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_2504.aux_sym_3966 m (y u) = aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_step_1308] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact h_step_31420.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_step_17688 := aux_sym_10106 x hx y hyc hy0 ((h_step_31420.and (aux_sym_8786.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.fld_2360 m x hx]⟩)
    apply h_step_33282
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => aux_sym_2504.emb m x) h_step_17688]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, aux_sym_8786.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem aux_lem_15660 : mvpolyComplexFinsetDef_7 := by
  intro h_step_41889 M T S g k aux_sym_9461 hT h_step_46734 aux_sym_9862 h_step_22743 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_step_22743
  let aux_sym_2664 : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j aux_sym_9461 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (aux_sym_6010 (g m x)) G = 0
  let aux_sym_1905 : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 j m G then h.2.choose else 0
  have h_step_40784 : ∀ j, j ∉ aux_sym_9461 → ∀ᶠ m in aux_sym_10496, aux_sym_2664 j m (aux_sym_1905 j m) := by
    intro j hj
    have aux_sym_5952 : mvpolyComplexEventuallyDef_16 δ S g (insert j aux_sym_9461) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine aux_sym_5952.mono fun m hm => ?_
    have hh : j ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 j m G := ⟨hj, hm⟩
    simp only [aux_sym_1905, dif_pos hh]
    exact hh.2.choose_spec
  have aux_sym_8921 : ∀ e m, (aux_sym_1905 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 e m G
    · simp only [aux_sym_1905, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [aux_sym_1905, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → finsetDef_114 (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ aux_sym_9461 →
        MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ aux_sym_9461 ∧
        MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m)) = 0
  have hcov : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ aux_sym_9461 → MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_step_25745, hF⟩ := h_step_41889 (X M.K 0) T hT.1 S (Option M.ι) F aux_sym_9862 hcov
  refine ⟨S', hsub, h_step_25745, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨aux_sym_1905, δ, hδ, aux_sym_8921, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ aux_sym_9461
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 e m G) := fun h => h.1 he
        simp only [aux_sym_1905, dif_neg hh, map_zero]
      · exact (h_step_40784 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (h_step_40784 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ aux_sym_9461
    · exfalso
      have h_step_27478 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_step_27478] at h_step_25745
      exact finset_of_tendsto_filter_lem T hT.1 h_step_25745
    · refine ⟨δ, (h_step_40784 j hj).mono fun m hm => ?_⟩
      refine ⟨mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m), ne_zero_of_mvpoly_complex_lem_5 j hm.1, ?_, (mvpoly_le_of_complex_lem_14 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := subset_of_mvpoly_complex_lem j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem aux_lem_18572 : aux_sym_1732 := by
  intro hC aux_sym_4670 h_step_41889 M T S g Λ Pm aux_sym_2504 k h_step_42819 δ hM hk hinj hT h_step_46734 hF hLc hδ aux_sym_8921 S' hS' aux_sym_9862 h_step_9502
  classical
  set aux_sym_9461 := Finset.univ.image h_step_42819 with h_step_35628
  have h_step_7040 : ∀ᶠ m in aux_sym_10496, ∀ j : M.ι, j ∉ aux_sym_9461 → ((Pm j m).vars ⊆ insert j aux_sym_9461 ∧
      ∀ x ∈ S m, MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ aux_sym_9461
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.linear_map_complex_fld
  have hz' : ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin M.K → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x :=
    hz.mono fun m hm => by
      obtain ⟨h_step_3633, aux_sym_1056, h1, -⟩ := hm
      exact ⟨h_step_3633, aux_sym_1056, h1⟩
  let h_step_9304 : ℕ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ → (Fin k → ℂ) → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ := fun m x' =>
    if h : aux_sym_2662.GL.linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819) m x' then h.choose else fun _ => x'
  let pc : ℕ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    mvpolyIdealComplexDef_9 (fun v => aux_sym_2504.aux_sym_3966 m (h_step_9304 m x' v)) 0
  have h_step_14192 : AuxNs3941 (aux_sym_2504.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have aux_sym_2202 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.pull S S' m,
      (pc m (aux_sym_2504.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (aux_sym_2504.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ aux_sym_9461 → F ∈ pc m (aux_sym_2504.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (aux_sym_2504.emb m x)) ∧
      (∀ F ∈ pc m (aux_sym_2504.emb m x), MvPolynomial.eval (aux_sym_6010 (g m x)) F = 0) := by
    filter_upwards [aux_sym_4670 M T S g Λ Pm aux_sym_2504 hF, h_step_46734, h_step_7040, h_step_9502, hF.encode, hz'] with m h1 h2 h3 h4 h5 aux_sym_10106
    intro x hx
    obtain ⟨hxS, h_step_2869⟩ := Finset.mem_filter.1 hx
    have aux_sym_6491 : aux_sym_2662.GL.linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819) m (aux_sym_2504.emb m x) := h4 _ h_step_2869
    have hΘ : h_step_9304 m (aux_sym_2504.emb m x) = aux_sym_6491.choose := by simp only [h_step_9304, dif_pos aux_sym_6491]
    have hs := aux_sym_6491.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_step_37854, h_step_25133⟩ := hs
    have h_step_18394 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, aux_sym_2504.f i m (h_step_9304 m (aux_sym_2504.emb m x) v) = 0) ∧
        aux_sym_2504.h m (h_step_9304 m (aux_sym_2504.emb m x) v) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
        ∀ i, (h_step_9304 m (aux_sym_2504.emb m x) v).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i :=
      h_step_25133.mono fun v aux_sym_6589 => ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun i => by
        have := congrFun aux_sym_6589.2.2 i
        simpa using this⟩
    have h_step_42433 : ∀ j, j ∉ aux_sym_9461 → (Pm j m).vars ⊆ insert j aux_sym_9461 ∧
        MvPolynomial.eval (aux_sym_6010 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have aux_sym_1439 := complex_eventually_eq_of_mvpoly_lem hF m x hxS k h_step_42819 hinj (h_step_9304 m (aux_sym_2504.emb m x)) hA h_step_37854 h_step_18394 h_step_42433 aux_sym_10106
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact mvpoly_complex_eq_zero_of_analytic_lem hM hF m x hxS k h_step_42819 hinj hTm (h_step_9304 m (aux_sym_2504.emb m x)) hA h_step_37854 h_step_18394 aux_sym_1439
      (h5 _ hx')
  have hne' : ∀ᶠ m in aux_sym_10496, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := aux_sym_9862
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (aux_sym_2504.pull S S' m).image fun x => pc m (aux_sym_2504.emb m x)
  have hcard : ∀ᶠ m in aux_sym_10496, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [aux_sym_2202, h_step_7040, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have h_step_23790 := hS' m hx'
    unfold AuxNs223.aux_sym_8053 at h_step_23790
    obtain ⟨x0, h_step_15470, -⟩ := Finset.mem_image.1 h_step_23790
    refine card_le_of_mvpoly_ideal_lem_4 hC aux_sym_9461 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, aux_sym_8921 j m⟩
      intro h0
      have h_step_51736 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 h_step_15470
      rw [h_step_51736]
      simp [mvpolyComplexCoeffDef_15]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_step_33782 h_step_6425 => hp3 F h_step_33782 h_step_6425⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (aux_sym_2504.emb m x))) K
  let aux_sym_6941 : Fin (K + 1) → finsetDef_114 (X M.K 0) := fun i m =>
    (aux_sym_2504.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.pull S S' m, ∃ i, x ∈ aux_sym_6941 i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_step_7504 : aux_sym_6058 T (aux_sym_2504.pull S S') := by
    obtain ⟨η, hη, hc⟩ := aux_sym_9862
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (aux_sym_2504.pull S S' m).image (aux_sym_2504.emb m) := by
      intro x' hx'
      have h_step_23790 := hS' m hx'
      unfold AuxNs223.aux_sym_8053 at h_step_23790
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 h_step_23790
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_step_34577, hFi⟩ :=
    h_step_41889 (X M.K 0) T hT.1 (aux_sym_2504.pull S S') (Fin (K + 1)) aux_sym_6941 h_step_7504 hcov
  have h_step_10578 : ∀ᶠ m in aux_sym_10496, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_step_34577
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_step_34577, ?_, ?_⟩
  · filter_upwards [aux_sym_2202, h_step_46734, hcard, h_step_10578] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have h_step_17305 := hsub m hp0
    have hxS := h_step_14192 m hxP
    have h_step_11200 := h_step_14192 m h_step_17305
    have h_step_54988 : pc m (aux_sym_2504.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (aux_sym_2504.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ h_step_17305)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_step_54988), min_eq_left (hlt _ hm0)] at c1 c2
    have h_step_44515 : pc m (aux_sym_2504.emb m x) = pc m (aux_sym_2504.emb m (p0 m)) :=
      (List.idxOf_inj h_step_54988).1 (c1.trans c2.symm)
    obtain ⟨h_step_19553, -⟩ := hR _ h_step_11200
    obtain ⟨h_step_49067, h_step_47711⟩ := hR x hxS
    refine ⟨?_, h_step_47711⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_step_49067 h_step_19553 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_step_44515] at hmem
    exact (hm _ h_step_17305).2.2.2.2 _ hmem
  · filter_upwards [h_step_10578] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem of_mvpoly_submodule_lem_3 {M : AuxNs400} {T : ℕ → ℝ} {S : AuxNs274 M.K 0} {g : AuxNs2351 M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {aux_sym_2504 : AuxNs223 M}
    (hT : aux_sym_2662.GL.aux_sym_4230 T) (hF : MvpolyFinrankSubmoduleStruct aux_sym_2504 T S g Λ Pm) (S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ)
    (aux_sym_446 : ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin aux_sym_2504.aux_sym_4937 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    eventuallyDef_9 (aux_sym_2504.pull S S') g := by
  filter_upwards [aux_sym_446 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, aux_sym_9449⟩ := hm
  have h_step_18917 : 0 < T m := by linarith
  have key : ∀ x ∈ aux_sym_2504.pull S S' m, ∀ x' ∈ aux_sym_2504.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := aux_iff_lem_1444.mp hx
    obtain ⟨h_step_48525, h2'⟩ := aux_iff_lem_1444.mp hx'
    funext e
    have e1 := complex_eq_lem_480 hF h1 e
    have e2 := complex_eq_lem_480 hF h_step_48525 e
    have aux_sym_8407 := (norm_le_pi_norm _ (aux_sym_2504.eg e)).trans (aux_sym_9449 _ h2)
    have aux_sym_6691 := (norm_le_pi_norm _ (aux_sym_2504.eg e)).trans (aux_sym_9449 _ h2')
    have aux_sym_7858 : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((aux_sym_2504.emb m x).1 - t0) (aux_sym_2504.eg e) - ((aux_sym_2504.emb m x').1 - t0) (aux_sym_2504.eg e)) := by
      simp only [aux_sym_6010] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have aux_sym_755 : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg h_step_18917.le, Real.rpow_two, sq]
    have aux_sym_5404 : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [aux_sym_7858, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_18917]
      have := (norm_sub_le _ _).trans (add_le_add aux_sym_8407 aux_sym_6691)
      rw [aux_sym_755] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this h_step_18917.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one h_step_18917]; linarith
    rw [Complex.norm_intCast] at aux_sym_5404
    have aux_sym_9087 : |g m x e - g m x' e| < 1 := by exact_mod_cast aux_sym_5404
    have := Int.abs_lt_one_iff.mp aux_sym_9087
    omega
  by_cases hn : (aux_sym_2504.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def auxDef_13509 (M : AuxNs400) (T : ℕ → ℝ) : Prop :=
  ∀ (S : AuxNs274 M.K 0) (g : AuxNs2351 M), AuxNs1625 M S g → aux_sym_6058 T S → eventuallyDef_9 S g → False

theorem aux_decl_171 (M : AuxNs400) (T : ℕ → ℝ) (hM : MvpolyComplexEvalStruct M) (fr : auxDef_9597 M T) (kill : auxDef_13509 M T)
    (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (aux_sym_9461 : Finset M.ι) (hT : aux_sym_2662.GL.aux_sym_4230 T) (hR : AuxNs1625 M S g)
    (hB : aux_sym_6058 T S) (hK : finsetCardDef_87 S g aux_sym_9461.card) :
    ∃ S' : AuxNs274 M.K 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ auxDef_7677 S' g aux_sym_9461 := by
  classical
  have pf := aux_sym_2662.F.LinearMapComplexNs6.aux_lem_7374
  obtain ⟨S1, hs1, hB1, hc1⟩ := aux_lem_15660 pf M T S g aux_sym_9461.card aux_sym_9461 hT hR hB hK rfl
  have hR1 : AuxNs1625 M S1 g := aux_lem_25635 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, aux_sym_8921, h_step_17180, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨aux_sym_448, h_step_6837, aux_sym_5852, h_step_35330⟩ := aux_sym_2662.GL.MatrixDetNs52.aux_lem_26309 M.K T S1 hB1
  have h_step_47396 : AuxNs1625 M aux_sym_448 g := aux_lem_25635 hR1 h_step_6837
  obtain ⟨aux_sym_8303, aux_sym_2504, h_step_52984, h_step_29065, hF⟩ := fr aux_sym_448 g hT h_step_47396 aux_sym_5852 h_step_35330 Pm δ aux_sym_8921
    (fun e => aux_lem_25635 (h_step_17180 e) h_step_6837)
  have h_step_30505 : AuxNs1625 M aux_sym_8303 g := aux_lem_25635 h_step_47396 h_step_52984
  have h_step_55900 : AuxNs3941 aux_sym_8303 S1 := aux_lem_13712 h_step_52984 h_step_6837
  have h_step_45956 : AuxNs3941 aux_sym_8303 S := aux_lem_13712 h_step_55900 hs1
  let h_step_42819 : Fin aux_sym_9461.card → M.ι := fun i => ((aux_sym_9461.equivFin.symm i : aux_sym_9461) : M.ι)
  have hJi : Function.Injective h_step_42819 := Subtype.val_injective.comp aux_sym_9461.equivFin.symm.injective
  have h_step_32882 : Finset.univ.image h_step_42819 = aux_sym_9461 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (aux_sym_9461.equivFin.symm i).2
    · intro he
      exact ⟨aux_sym_9461.equivFin ⟨e, he⟩, by simp [h_step_42819]⟩
  have h_step_55439 : mvpolyComplexEventuallyDef_7 aux_sym_8303 g Pm (Finset.univ.image h_step_42819) := by
    rw [h_step_32882]
    exact of_mvpoly_complex_lem_23 hlc h_step_55900
  obtain ⟨h_step_24503, hInt, aux_sym_3375⟩ := aux_lem_6646 M T aux_sym_8303 g (aux_sym_2662.GL.Loc T aux_sym_448) Pm aux_sym_2504 hT hF
  obtain ⟨S', hs', hB', hex⟩ := aux_sym_2662.aux_sym_214.aux_lem_18022 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ aux_sym_2504.aux_sym_2268 aux_sym_2504.aux_sym_4054 aux_sym_9461.card T hT.1
    (aux_sym_2504.aux_sym_8053 aux_sym_8303) (h_step_24503 h_step_29065)
    hF.base aux_sym_2504.f hF.fld_811 hF.fld_662 aux_sym_2504.h hF.fld_2504 (aux_sym_2504.eg ∘ h_step_42819) (hF.fld_936.comp hJi)
    (hInt aux_sym_9461.card h_step_42819)
  obtain ⟨hps, h_step_21788⟩ := aux_sym_3375 S' hs' hB'
  have hpS : AuxNs3941 (aux_sym_2504.pull aux_sym_8303 S') S := aux_lem_13712 hps h_step_45956
  rcases hex with hw | ⟨aux_sym_6640, hrel⟩ | ⟨-, -, aux_sym_446⟩ | h4 | ⟨aux_sym_6640, h5⟩
  · obtain ⟨v, h_step_48820, aux_sym_6589⟩ := aux_lem_32015 M T aux_sym_8303 g (aux_sym_2662.GL.Loc T aux_sym_448) Pm aux_sym_2504 hT hF S' hs' hw
    rw [h_step_35330 _ (aux_lem_13712 hps h_step_52984) h_step_21788] at aux_sym_6589
    exact (h_step_48820 aux_sym_6589).elim
  · refine ⟨aux_sym_2504.pull aux_sym_8303 S', hpS, h_step_21788, ?_⟩
    have h2 := aux_lem_3267 M T aux_sym_8303 g (aux_sym_2662.GL.Loc T aux_sym_448) Pm aux_sym_2504 hT hF aux_sym_9461.card h_step_42819 hJi S' hs' hrel
    rwa [h_step_32882] at h2
  · exact (kill _ g (aux_lem_25635 hR hpS) h_step_21788 (of_mvpoly_submodule_lem_3 hT hF S' aux_sym_446)).elim
  · exact (aux_lem_9296 aux_lem_8663 M T aux_sym_8303 g (aux_sym_2662.GL.Loc T aux_sym_448) Pm aux_sym_2504 aux_sym_9461.card h_step_42819 hT h_step_30505 hF h_step_55439 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, h_step_54856, hR'', hC''⟩ := aux_lem_18572 aux_sym_2662.B.AuxNs95.aux_lem_14430 aux_lem_8663 pf M T aux_sym_8303
      g (aux_sym_2662.GL.Loc T aux_sym_448) Pm aux_sym_2504 aux_sym_9461.card h_step_42819 δ hM aux_sym_6640 hJi hT h_step_30505 hF h_step_55439 hδ aux_sym_8921 S' hs' hB' h5
    exact (kill S'' g' hR'' h_step_54856 hC'').elim

theorem aux_decl_209 (M : AuxNs400) (T : ℕ → ℝ) (hM : MvpolyComplexEvalStruct M) (fr : auxDef_9597 M T) (kill : auxDef_13509 M T)
    (S : AuxNs274 M.K 0) (g : AuxNs2351 M) (hT : aux_sym_2662.GL.aux_sym_4230 T) (hR : AuxNs1625 M S g) (hB : aux_sym_6058 T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : AuxNs274 M.K 0), AuxNs1625 M S g → aux_sym_6058 T S → finsetCardDef_87 S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := aux_decl_171 M T hM fr kill S g ∅ hT hR hB hK
      exact aux_lem_30155 hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : AuxNs274 M.K 0) (δ : ℕ), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, mvpolyComplexEventuallyDef_16 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, aux_lem_6888 S, hB, le_rfl, by simp⟩
        · intro J h_step_48746 _ ih2 hc
          obtain ⟨S1, h_step_52365, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨aux_sym_7370, aux_sym_4074, aux_sym_4104, aux_sym_2499, hrel⟩ := aux_decl_171 M T hM fr kill S1 g J hT (aux_lem_25635 hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J h_step_48746)]; exact aux_lem_6113 hK hs1)
          refine ⟨aux_sym_7370, max h_step_52365 aux_sym_2499, aux_lem_13712 aux_sym_4074 hs1, aux_sym_4104, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact of_finset_lem_221 hrel (le_max_right _ _)
          · exact of_finset_lem_221 (of_finset_lem_7 (hr1 J' hJ') aux_sym_4074) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J aux_sym_5952 => (Finset.mem_powersetCard.mp aux_sym_5952).2)
      exact ih S' (aux_lem_25635 hR hs') hB'
        ⟨δ, hδ, fun J aux_sym_5952 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, aux_sym_5952⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (aux_sym_2662.AuxNs667.aux_lem_32891 S g)

end

end aux_sym_9078.AuxNs20.D
