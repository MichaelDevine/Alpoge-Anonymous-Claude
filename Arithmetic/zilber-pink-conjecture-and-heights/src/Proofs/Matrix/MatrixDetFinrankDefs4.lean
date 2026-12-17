import Proofs.Matrix.MatrixDetFinrank29
import Proofs.Complex.ComplexMod20

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.C
open Matrix Complex
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_135 aux_sym_47)
open aux_sym_6671.L (aux_sym_10576 det_ne_zero_lem_7 aux_eq_zero_lem_1359 aux_sym_7426 aux_eq_lem_10532 aux_eq_lem_15457)
variable {n : ℕ} {L : MatrixSumStruct n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure AuxStruct153 {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, auxDef_241 L J₀ J B}
  wt : ∀ J B, auxDef_241 L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, auxDef_241 L J₀ J B → f (aux_sym_7426 ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, auxDef_241 L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * aux_sym_9261 L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def aux_sym_98 (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), AuxStruct153 L J₀ Γ k f ∧
  ∀ J ∈ aux_sym_6671.aux_sym_94 L J₀, F J = 0 ↔ ∀ B, auxDef_241 L J₀ J B → f B = 0}

theorem aux_eq_lem_3413 : aux_sym_6671.aux_sym_223 L J₀ Γ = aux_sym_2832.aux_sym_223 (aux_sym_6671.aux_sym_94 L J₀) (aux_sym_98 L J₀ Γ (aux_sym_6671.aux_sym_3558 L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, auxDef_241 L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, auxDef_241 L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, aux_sym_6671.AuxNs2025 L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ aux_sym_6671.aux_sym_94 L J₀, F J = 0 ↔ ∀ B, auxDef_241 L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem complex_analytic_of_matrix_lem_7 {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem aux_sym_204 (μ₀ : Fin n → ℂ) (f : aux_sym_2504 (auxDef_10108 L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ aux_sym_8744 L 0 ℂ 2) (B : aux_sym_2504 (auxDef_10108 L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ 0 ⬝ᵥ s) * f B := by
  rw [aux_lem_8145 two_ne_zero hs, aux_eq_zero_lem_1359, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, aux_sym_2832.aux_sym_2758, mul_zero, exp_zero, one_mul]
  rfl

theorem sum_lem_47 {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → aux_sym_2504 (auxDef_10108 L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, AuxNs2025 (auxDef_10108 L) μ₀ Γ k χ (f χ)) : AuxNs2025 (auxDef_10108 L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := aux_sym_204 μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem iff_of_complex_lem_31 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) {d : ℕ} (hd : d = aux_sym_6671.aux_sym_3558 L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : AuxStruct153 L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : auxDef_241 L J₀ J F) : (∀ B, auxDef_241 L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, aux_sym_8753⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) aux_sym_8753).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem complex_eq_lem_68 (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = aux_sym_7426 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) (ar : ∀ γ ∈ Γ, aux_sym_6671.auxDef_4889 L J₀ γ) {f : aux_sym_2504 (auxDef_10108 L) (aux_sym_4184 J₀) → ℂ} (m : AuxStruct153 L J₀ Γ k f) :
    AuxNs2025 (auxDef_10108 L) (aux_sym_4184 J₀) Γ k 0 fun B => f fun i j => ((aux_sym_9261 L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (aux_sym_3558 (auxDef_10108 L) (aux_sym_4184 J₀))) ℂ, (aux_sym_9261 L ℂ)⁻¹ * (aux_sym_9261 L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (det_ne_zero_lem_7 (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (complex_analytic_of_matrix_lem_7 _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => aux_sym_204 _ (fun B => f fun i j => ((aux_sym_9261 L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := aux_lem_5061 h b
    exact ⟨J, show auxDef_241 L J₀ J ((aux_sym_9261 L ℂ)⁻¹ * (aux_sym_9261 L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := aux_lem_5061 h b
  · show f ((aux_sym_9261 L ℂ)⁻¹ * (aux_sym_9261 L ℂ * of F * g) :) * _ = f ((aux_sym_9261 L ℂ)⁻¹ * (aux_sym_9261 L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := complex_lem_254 h ((aux_iff_lem_1330 h).2 (ar γ g)) p
    rw [complex_eq_lem_68] at e1 e2
    show f ((aux_sym_9261 L ℂ)⁻¹ * ((aux_sym_7426 ℂ γ)ᵀ * (aux_sym_9261 L ℂ * of F)) :) = f ((aux_sym_9261 L ℂ)⁻¹ * (aux_sym_9261 L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (aux_eq_lem_14501 h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * aux_sym_9261 L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, aux_sym_7858⟩ := complex_lem_254 h u p
    show ‖f ((aux_sym_9261 L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (aux_sym_9261 L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, aux_sym_7858]
    exact q J' F' p'

theorem aux_decl_44 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) (ar : ∀ γ ∈ Γ, aux_sym_6671.auxDef_4889 L J₀ γ) {f : aux_sym_2504 (auxDef_10108 L) (aux_sym_4184 J₀) → ℂ}
    (m : AuxNs2025 (auxDef_10108 L) (aux_sym_4184 J₀) Γ k 0 f) : AuxStruct153 L J₀ Γ k fun F => f fun i j => (aux_sym_9261 L ℂ * of F) i j := by
  refine ⟨m.holo.comp (complex_analytic_of_matrix_lem_7 _ _) fun F ⟨J, p⟩ => ⟨_, (aux_iff_lem_1463 h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (aux_sym_9261 L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((aux_iff_lem_1463 h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((aux_iff_lem_1463 h F).2 p))
    show aux_sym_9261 L ℂ * (aux_sym_7426 ℂ γ * of F) = (aux_sym_7426 ℂ γ⁻¹)ᵀ * (aux_sym_9261 L ℂ * of F)
    conv_lhs => rw [← aux_eq_lem_15457 (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_7426 ℂ γ⁻¹), (aux_eq_lem_10532 γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (aux_eq_lem_14501 h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((aux_iff_lem_1463 h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * aux_sym_9261 L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, aux_sym_7858⟩ := complex_lem_254 h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (aux_eq_lem_14501 h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, aux_sym_3055, aux_sym_2416⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, aux_sym_2416, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ aux_sym_3055.isUnit]
    have aux_sym_7014 : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ aux_sym_3055.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z aux_sym_7014
    have y := m.wt _ _ ((aux_iff_lem_1463 h F').2 p') t aux_sym_7014
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (aux_sym_9261 L ℂ * of B₀) :)‖ ≤ C at x
    change f (aux_sym_9261 L ℂ * of F' * t :) * _ = f (aux_sym_9261 L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (aux_sym_9261 L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (aux_sym_9261 L ℂ * of F :)‖ = N, norm_nonneg (f (aux_sym_9261 L ℂ * of F :)) = hN at x ⊢
    rw [aux_sym_7858, z, aux_sym_2281.AuxNs2912.aux_decl_156, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem aux_iff_lem_1084 (U : Set (Fin n → ℚ)) :
    aux_sym_4184 J ∈ aux_sym_2832.submoduleDef_84 ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := aux_sym_135 J) ?_⟩
  · rw [← aux_eq_lem_4479 J, ← one_smul ℂ (aux_sym_4184 J)]
    generalize aux_sym_4184 J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [aux_sym_6886]
    | zero => convert Submodule.zero_mem _; funext i; simp [aux_sym_6886]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [aux_sym_6886]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [aux_sym_135]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [aux_sym_135]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [aux_sym_135]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [aux_sym_135]

theorem aux_iff_lem_1045 {J' : Fin n → ℝ} : Eqv (auxDef_10108 L) Γ (aux_sym_4184 J) (aux_sym_4184 J') ↔ ∃ γ ∈ Γ, J' = aux_sym_47 γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ aux_sym_4184 J = aux_sym_4184 (aux_sym_47 γ J) := fun γ => by
    rw [aux_eq_zero_lem_1359, add_zero, mul_one, aux_sym_47, ← eq_of_matrix_lem_709, complex_eq_lem_68]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact aux_injective_lem_104 (p.trans (e γ))

theorem aux_lem_25166 : auxDef_7457 := fun H n L J₀ Γ h ar => by
  have z := H n (auxDef_10108 L) (aux_sym_4184 J₀) Γ (aux_sym_8783 L J₀ h) ⟨fun γ g => (aux_iff_lem_1330 h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((aux_iff_lem_1330 h).1 g)⟩⟩
  have mp : Set.MapsTo aux_sym_4184 (aux_sym_6671.aux_sym_94 L J₀) (AuxNs1671.aux_sym_94 (auxDef_10108 L) (aux_sym_4184 J₀)) := fun J j => (aux_lem_9343 h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ aux_sym_6671.aux_sym_94 L J₀, aux_sym_47 γ J ∈ aux_sym_6671.aux_sym_94 L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have aux_sym_9054 : ∀ U, aux_sym_108 (auxDef_10108 L) (aux_sym_4184 J₀) U = aux_sym_4184 '' aux_sym_6671.aux_sym_108 L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (aux_lem_2630 h).le m.1
      exact ⟨J, ⟨j, (aux_iff_lem_1084 _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (aux_iff_lem_1084 _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ aux_sym_6671.aux_sym_108 L J₀ U, J = aux_sym_47 γ J'} =
      aux_sym_6671.aux_sym_94 L J₀ ∩ aux_sym_4184 ⁻¹' aux_sym_2832.aux_decl_443 (Eqv (auxDef_10108 L) Γ) (aux_sym_108 (auxDef_10108 L) (aux_sym_4184 J₀) U) := fun U => Set.ext fun J => by
    rw [aux_sym_9054]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, aux_iff_lem_1045.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := aux_iff_lem_1045.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := aux_sym_3069 (𝓕 := aux_sym_98 L J₀ Γ (aux_sym_3558 (auxDef_10108 L) (aux_sym_4184 J₀))) (S := aux_sym_6671.AuxNs5216 L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = aux_sym_47 γ p)
    (𝓖 := aux_sym_4531 (auxDef_10108 L) (aux_sym_4184 J₀) Γ) (T := AuxNs5216 (auxDef_10108 L) (aux_sym_4184 J₀) Γ) (R' := Eqv (auxDef_10108 L) Γ) (aux_lem_2630 h).symm
    (aux_sym_7200 mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ aux_sym_4184, ⟨k, _, aux_decl_44 h ar.1 (sum_lem_47 fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (aux_eq_lem_14501 h) j
      exact ⟨fun e B p => (b _ _ ((aux_iff_lem_1463 h B).2 p)).1 e, fun e => (b _ _ ((aux_iff_lem_1463 h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (aux_sym_5657 mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ aux_sym_6886, ⟨k, {0}, fun _ B => f fun i j => ((aux_sym_9261 L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := aux_lem_5061 h p
      rw [Finset.sum_singleton, Function.comp_apply, aux_eq_lem_4479, b J q.1, iff_of_complex_lem_31 h (aux_eq_lem_14501 h) a q]
      show _ ↔ f ((aux_sym_9261 L ℂ)⁻¹ * (aux_sym_9261 L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_7 (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, aux_eq_lem_4479]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, aux_sym_9054 U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (aux_sym_9054 U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, aux_iff_lem_1045.2 ⟨γ, g, e⟩⟩, fun e => aux_iff_lem_1045.1 e.2⟩) z
  rw [show Module.finrank ℚ (auxDef_10108 L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, aux_eq_lem_14501 h] at z
  unfold aux_sym_6671.auxDef_3 aux_sym_6671.auxDef_13087 aux_sym_6671.auxDef_552 aux_sym_6671.auxDef_1201 aux_sym_6671.aux_sym_3781 aux_sym_6671.dim aux_sym_6671.aux_decl_20 aux_sym_6671.auxDef_14139
  rw [aux_eq_lem_3413]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show aux_sym_2832.aux_decl_443 (fun p q => ∃ γ ∈ Γ, q = aux_sym_47 γ p) {x} = {q | ∃ γ ∈ Γ, q = aux_sym_47 γ x} from
    Set.ext fun _ => exists_eq_left] at this
end AuxNs1671.C
