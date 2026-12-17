import Proofs.MvPolynomial.MvpolyComplexDeriv6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq47
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero5
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists3

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs6332.AuxNs755
open MvPolynomial Filter Topology Metric K aux_sym_6671.Z
open aux_sym_9078.F (aux_sym_4014)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem mvpoly_complex_lem_22 (R : ℕ) : {P : MvPolynomial σ ℂ | AuxNs30 R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : aux_sym_5412 σ R => AuxNs4118.aux_lem_8175 R).image aux_sym_9551).subset fun P h => ⟨fun m => P.coeff (aux_sym_1403 m), fun m => h.2 _, coeff_eq_of_mvpoly_lem_9 h.1⟩
theorem aux_sym_5581 {z : ℂ} (h : aux_sym_1701 R z) : z ∈ aux_sym_4014 := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem aux_sym_5721 (b : σ → ℂ) : b ∈ aux_sym_3093 b := (zeroLocus_span _).ge fun _ p => p.2
theorem aux_sym_3679 (h : aux_sym_7604 R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ aux_sym_3093 b → S y := by
  obtain ⟨f, e⟩ : ∃ f : AuxNs165.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, AuxNs165.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | AuxNs30 R P}, ∀ Q ∈ {P | AuxNs30 R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (mvpoly_complex_lem_22 R)).2 fun P _ => (eventually_all_finite (mvpoly_complex_lem_22 R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (aux_sym_9758 _ (fun j => aux_sym_5581 (p.2 j)) i) (aux_sym_9758 _ (fun j => aux_sym_5581 (q.2 j)) i)

theorem aux_sym_7632 : mvpolyComplexDef_11 := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (aux_sym_4014 : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (aux_sym_4293 (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := aux_sym_3093) (aux_sym_7755 aux_sym_4014) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := aux_sym_360.exists_of_complex_lem_9 b
  obtain ⟨f, aux_sym_1305, H⟩ := A.aux_decl_349 s σ b I bs
  obtain ⟨β, ⟨aux_sym_5420, e1⟩, e2, -⟩ := H b (aux_sym_5721 b) aux_sym_1305
  have e := e2.self_of_nhds (aux_sym_5721 b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := aux_sym_5420.continuousAt.tendsto; rwa [← e] at this
  have k := aux_sym_2745 (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [aux_sym_5420.eventually_analyticAt, e1, t.eventually (aux_sym_3679 h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 aux_sym_6438 using ⟨a1.differentiableAt, a3 a2.1, aux_sym_6438⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ aux_sym_5721 y), ← e] at a2)

theorem aux_sym_4091 : auxDef_2806 := fun σ _ R S P b n h d z x s => by
  classical
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card σ) 0 := ⟨n⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) h).comp
  obtain ⟨xs, hx⟩ := aux_sym_4680 (μ := aux_sym_5412 σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := aux_le_lem_3231 b (aux_decl_368 ℂ (aux_sym_5412 σ R → σ → ℂ))
  obtain ⟨⟨aux_sym_7479, ⟨a, e⟩, q⟩, -⟩ := AuxNs366.aux_lem_6471 Unit (aux_sym_5412 σ R → σ → ℂ) _ (AuxNs4961.aux_sym_7269 b) (aux_le_lem_3231 b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : aux_sym_5412 σ R → ℂ, (∀ m, eval (p.2 m) (aux_sym_9551 c) = 0) → ∀ x, S x → eval x (aux_sym_9551 c) = 0) (aux_lem_3209 b) () () xs (by simpa only [eval_sum_eq_lem_15] using hx)
  have al := AuxNs366.aux_sym_8548.1 Unit _ _ (AuxNs4961.aux_sym_7269 (AuxNs4961.aux_sym_7269 b)) (AuxNs4961.aux_sym_151 (aux_le_lem_3231 b _)) (AuxNs4961.aux_sym_151 c) () aux_sym_7479 (·.elim) q
  rw [AuxNs4961.aux_eq_lem_6854, AuxNs4961.aux_eq_lem_6854] at al
  have := e (fun m => P.coeff (aux_sym_1403 m))
  rw [coeff_eq_of_mvpoly_lem_9 d] at this
  exact this (fun m => z _ (a m) fun j => AuxNs924.aux_sym_8505 (al (m, j)) (AuxNs4961.up le_rfl)) x s

end aux_sym_4729.AuxNs6332.AuxNs755
