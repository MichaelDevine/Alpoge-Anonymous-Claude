import Proofs.MvPolynomial.MvpolyMatrixTrace11
import Proofs.Scheme.SchemeMvpolyMatrixMem
import Proofs.NumberField.NumberFieldMvpolyFinrank40

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_7646
open Matrix Complex MvPolynomial Filter Topology
open aux_sym_9078 aux_sym_2832 aux_sym_9078.aux_sym_7320.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def aux_sym_5085 (M : ℕ) (P : MvPolynomial (aux_sym_3063 g r M) ℂ) : Set (W g r) := {w | ∃ T, AuxNs297 w T ∧ eval (aux_sym_2832.co M T) P = 0}

theorem AuxNs297.eq (h1 : AuxNs382) (aux_sym_2187 : auxDef_13014) {w : W g r} {ε : ℝ} (c : aux_sym_10149 ε w.1) {T T'} (h : AuxNs297 w T) (h' : AuxNs297 w T') : T' = T := by
  rw [← ((aux_sym_2187 g r).1 T h.1).1, ← ((aux_sym_2187 g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    aux_eq_lem_5623 h1 h.2.1.1 h'.2.1.1 (aux_eq_lem_13442 h1 c h.2.1 h'.2.1.2)]

theorem aux_sym_3679 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ aux_sym_10858 g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (eventually_nhds_lem_7 h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem aux_lem_11905 (aux_sym_8407 : aux_sym_10729) (P : MvPolynomial (aux_sym_3063 g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → aux_sym_3628 (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ aux_sym_10858 g r) :
    AnalyticAt ℂ (fun y => eval (aux_sym_2832.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => aux_sym_2832.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((aux_sym_8407 g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem mvpoly_complex_iff_lem_11 {𝒯} (b : DetComplexDerivStruct g r M 𝒯) {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {P : MvPolynomial (aux_sym_3063 g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (aux_sym_3063 g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ aux_sym_10858 g r,
      aux_sym_47 γ.1 T ∈ aux_sym_10858 g r → (eval (aux_sym_2832.co M (aux_sym_47 γ.1 T)) P' = 0 ↔ eval (aux_sym_2832.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← aux_decl_721 hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem aux_lem_29891 {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : AuxNs297 (w + a • u) T) (h' : AuxNs297 (w + b • u) T) (s : ℝ) :
    AuxNs297 (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have aux_sym_5336 := k (h.2.2.1.symm.trans h'.2.2.1)
  have aux_sym_5555 := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, aux_sym_822 (aux_sym_358 T) * (w + c • u).1 = (w + c • u).1 * aux_sym_822 (aux_sym_358 T) ↔
      aux_sym_822 (aux_sym_358 T) * w.1 - w.1 * aux_sym_822 (aux_sym_358 T) + c • (aux_sym_822 (aux_sym_358 T) * u.1 - u.1 * aux_sym_822 (aux_sym_358 T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have aux_sym_3657 := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [aux_sym_3657] using (e a).1 h.2.1.2)⟩, by simpa [aux_sym_5336] using h.2.2.1, by
    simpa [aux_sym_5555] using h.2.2.2⟩

variable (f : aux_sym_7320.Frame) (aux_sym_2187 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) (h_step_11721 : aux_sym_3620.complexAnalyticEventuallyDef_11)
include f aux_sym_2187 aux_sym_8407 h_step_11721

theorem mem_of_mvpoly_complex_lem_9 {P : MvPolynomial (aux_sym_3063 g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, aux_sym_10149 ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ aux_sym_5085 M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ aux_sym_5085 M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (aux_sym_6975 g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × aux_sym_3628 g → aux_sym_3628 (g + r) := fun p => aux_sym_283 p.2 (w + p.1 • u).2.1 (aux_sym_267 (w + p.1 • u).2.2)
  have h_step_50578 : Continuous Φ := (aux_sym_2187 g r).2.2.2.2.2.1.comp (f := fun p : ℝ × aux_sym_3628 g => (p.2, (w + p.1 • u).2.1,
    aux_sym_267 (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (aux_decl_68 (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (aux_sym_1588 f.aux_sym_9303 b)).inter_right
    (isClosed_eq h_step_50578.matrix_transpose h_step_50578)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (aux_sym_261 (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, h_step_50578.matrix_elem _ _]))
  refine aux_sym_2838 (Z := {s | w + s • u ∈ aux_sym_5085 M P}) (fun s _ H => ?_) hs h
  refine (aux_decl_117 h_step_11721 (.inl ()) (U := {x | aux_decl_68 x ∈ aux_sym_10858 g r}) (f := fun x => eval (aux_sym_2832.co M (aux_decl_68 x)) P) (aux_lem_21296 w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ => ⟨_, (aux_iff_lem_544 f.aux_sym_9303 aux_sym_2187 w u s' x1).1 (aux_sym_9368 ▸ aux_sym_9616), aux_sym_647⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ aux_sym_10858 g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, aux_sym_283]⟩
    exact ⟨aux_lem_11905 aux_sym_8407 P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_4990 (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (aux_sym_3679 m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', aux_sym_358 T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((aux_sym_2187 g r).1 T h1.1).1
    refine ⟨_, ⟨(s', aux_sym_358 T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).aux_sym_2926 f.aux_sym_9303 h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', aux_sym_358 T))ᵀ = Φ (s', aux_sym_358 T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(aux_iff_lem_544 f.aux_sym_9303 aux_sym_2187 w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248

omit aux_sym_2187 in
theorem aux_decl_601 (G : AuxStruct184) (l : aux_sym_3875) (cn : mvpolyComplexDistDef_10) {R : ℕ} (lv : AuxNs34 6 g M) (aux_sym_8806 : aux_sym_9622 g r M R) (A : aux_sym_3620.aux_sym_8606 g M R) {𝒯}
    (b : DetComplexDerivStruct g r M 𝒯) {P : MvPolynomial (aux_sym_3063 g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, aux_sym_10149 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : aux_sym_3620.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ aux_sym_5085 M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ aux_sym_5085 M P := by
  classical
  have aux_sym_2187 := l.fld_558
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 A
  obtain ⟨Γ, g1, g2⟩ := AuxNs334 f l.fld_164 aux_sym_2187 (A.mono (aux_sym_3620.aux_le_lem_6896 1 R)) (aux_sym_3620.aux_sym_8093 1 ((Nat.le_add_left r g).trans aux_sym_8806.2))
  rw [aux_sym_3620.aux_eq_lem_9873] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = aux_sym_3620.aux_sym_8248 (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + aux_sym_3620.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (aux_sym_3620.aux_sym_302 (k := 13) hR ((aux_sym_3620.Le.aux_decl_256 g1).mul fun h =>
    (aux_sym_3620.aux_le_lem_2757 (by simp) _).trans (aux_sym_3620.aux_lem_19385 98 (aux_sym_3620.aux_sym_302 (k := 12) hR (by
      rw [Fintype.card_unit]; have := aux_sym_3620.aux_le_lem_6896 12 R; have := aux_sym_3620.up (k := 12) (le_refl (aux_sym_3620.E 9 R)); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))))) hQ⟩
  have aux_sym_4884 : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have aux_sym_9284 : 0 < Q * Q := Nat.mul_pos aux_sym_4884 aux_sym_4884
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h aux_sym_9284
  have aux_sym_3759 : (0 : ℝ) < N := Nat.cast_pos.2 aux_sym_9284
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg aux_sym_3759.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) aux_sym_3759.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have aux_sym_5336 := (c _ (I k hk)).1.aux_sym_2926 f.aux_sym_9303 (t1 k hk).2.1
    have aux_sym_5555 := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => aux_le_lem_10267 (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have aux_sym_3657 := ((f.aux_sym_9303 g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at aux_sym_5555
    refine le_trans ?_ ((add_le_add_right aux_sym_5555 (Fintype.card (aux_sym_6975 g))).trans (aux_sym_3620.aux_le_lem_8827 hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)))
    exact le_trans (by linarith! [aux_sym_3657]) (aux_sym_5336.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ aux_sym_3620.aux_le_lem_179 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ aux_sym_3620.aux_le_lem_179 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ AuxNs3229 δ ∧ auxDef_5027 (aux_sym_47 δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, aux_sym_5270⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ aux_sym_5270).2.1
  by_cases inj : Set.InjOn (fun k => aux_sym_47 δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (aux_sym_47 δ⁻¹.1) e
    rw [aux_sym_3653 G l i (t1 k (hS k hk).1).1, aux_sym_3653 G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, aux_lem_29891 (by simpa [div_left_inj' aux_sym_3759.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.fld_164 aux_sym_2187 i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := mvpoly_complex_iff_lem_11 b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ aux_sym_10858 g r, AuxNs2290 w' u' s T' → ∃ T₀, T' = aux_sym_47 δ.1 T₀ ∧ AuxNs297 (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := aux_sym_9938 G l (aux_lem_7420 l i) m
      have e := aux_sym_3653 G l (aux_lem_7420 l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (aux_iff_lem_544 f.aux_sym_9303 aux_sym_2187 _ _ s m).1 q)⟩
  choose! κ h_step_29649 h_step_34223 using fun p (hp : p ∈ S.image fun k => aux_sym_47 δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, aux_sym_1252, aux_sym_8663, -, ⟨z, aux_sym_7014, aux_sym_619⟩, aux_sym_1726⟩ := cn g M lv r R aux_sym_8806 R 2 Unit
    {F : MvPolynomial (aux_sym_4990 (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, AuxNs2290 w' u' (y (.inl ())) (aux_decl_68 y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 aux_sym_9284) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (h_step_29649 p hp)
      have q := (aux_iff_lem_544 f.aux_sym_9303 aux_sym_2187 _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [h_step_34223 p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, AuxNs2290 w' u' (d t ()) (T' t) := fun t ht =>
    aux_lem_21296 w' u' (Sum.elim (d t) (aux_sym_261 (T' t))) fun F a b => (aux_sym_1726 t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun aux_sym_8663 ()
  have x := I _ (hS _ (h_step_29649 p' hp)).1
  have := aux_sym_8474 (p := fun y => ∃ T₁ ∈ aux_sym_10858 g r, AuxNs2290 w' u' y T₁ ∧ eval (aux_sym_2832.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (aux_sym_1726 t ht).1 ()⟩) fun H => aux_sym_619 (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H aux_sym_7014
      obtain ⟨T₀, e0, aux_sym_3129⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, aux_sym_2778⟩ := back _ _ (r1.2 z aux_sym_7014) ((show d z () = _ from e.trans d0) ▸ q z aux_sym_7014)
      rw [← aux_sym_1252, e0, e1, AuxNs297.eq f.aux_sym_9303 aux_sym_2187 (c _ x).1 aux_sym_3129 aux_sym_2778])
  refine mem_of_mvpoly_complex_lem_9 f aux_sym_2187 aux_sym_8407 h_step_11721 (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ aux_sym_3759.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, aux_sym_3129⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ aux_sym_3759.ne'] at aux_sym_3129
  exact ⟨_, aux_sym_3129, (p2 _ aux_sym_3129.1 m).1 y⟩

end AuxNs893.aux_sym_7646
