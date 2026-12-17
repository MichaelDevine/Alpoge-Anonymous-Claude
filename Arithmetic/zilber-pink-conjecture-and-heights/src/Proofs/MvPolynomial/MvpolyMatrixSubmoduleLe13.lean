import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.General.AuxLemmas1497
import Proofs.MvPolynomial.MvpolyPolySubmodule15
import Proofs.General.AuxLemmas498
import Proofs.MvPolynomial.MvpolyMatrixComplex76
import Proofs.Matrix.MatrixDetLinearMap13
import Proofs.MvPolynomial.MvpolyMatrixDetMem5

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs893.C.AuxNs539
open Filter Topology AuxNs6402 MvPolynomial
open aux_sym_3620 (aux_sym_5576 mvpolyComplexNormDef_13 aux_sym_10302)
open aux_sym_3620.C (aux_sym_3200 elim complex_analytic_eq_zero_of_frequently_lem aux_lem_5346 mvpoly_complex_eq_zero_lem_10 aux_lem_31006)

theorem aux_lem_23572 {ι : Type} (D : ℕ) : ∀ f ∈ W ([] : List (aux_sym_6047 ι)) ^ D,
    ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x := by
  have ad : ∀ (D : ℕ) (f f' : aux_sym_6047 ι), (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x) →
      (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f' x) →
      ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = (f + f') x :=
    fun D f f' ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', (totalDegree_add _ _).trans (max_le a a'), fun x => by simp [b, b']⟩
  induction D with
  | zero =>
    intro f hf
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_zero (W ([] : List (aux_sym_6047 ι))) ▸ hf)
    exact ⟨C y, by simp, fun x => by simp⟩
  | succ D ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun m hm n hn => ?_) (ad _)
    obtain ⟨F, a, b⟩ := ih m hm
    obtain ⟨F', a', b'⟩ : ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ 1 ∧ ∀ x, eval x F = n x := by
      induction hn using Submodule.span_induction with
      | mem u hu =>
        rcases hu with (rfl | ⟨i, rfl⟩) | h
        exacts [⟨1, by simp, fun x => by simp⟩, ⟨X i, by simp, fun x => by simp⟩, absurd h (by simp)]
      | zero => exact ⟨0, by simp, fun x => by simp⟩
      | add u v _ _ p q => exact ad _ _ _ p q
      | smul c u _ p =>
        obtain ⟨F, a, b⟩ := p
        exact ⟨c • F, (totalDegree_smul_le _ _).trans a, fun x => by simp [b]⟩
    exact ⟨F * F', (totalDegree_mul _ _).trans (add_le_add a a'), fun x => by simp [b, b']⟩

section
variable {I A B N ν : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] {ψ : N → (A → ℂ) × (B → ℂ) → ℂ}

variable (ψ) in
def aux_sym_1905 (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧ (∀ᶠ s in 𝓝 0, ∀ n, ψ n (d s, ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, eval ![d s e, d s e'] H = 0

theorem of_complex_analytic_lem_4 (wd : aux_sym_3200) {y : (I → ℝ) → B → ℂ} (aux_sym_2778 : Continuous y) (y2 : y.Injective) {G : aux_sym_6047 (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (ψ n) (fun a => p (.inl a), y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0)
    (h : ¬ AuxNs3786.polyEventuallyNhdsDef G (Finset.univ.map .inl) p) : aux_sym_1905 ψ (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have aux_sym_8753 := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, aux_sym_8244, aux_sym_10718⟩ := complex_analytic_eq_zero_of_frequently_lem wd (A ⊕ B) (N ⊕ A × A) (fun i z => i.elim
    (fun n => ψ n (fun a => p (.inl a) + z (.inl a), y (p ∘ .inr) + fun b => z (.inr b))) fun e => eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e)) (fun z => z (.inr j)) (by
      rintro (n | e)
      exacts [(h1 n).comp_of_eq ((analyticAt_pi_iff.2 a1).prod a2) (Prod.ext (funext fun _ => add_zero _) (add_zero _)),
        (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) aux_sym_8753) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this n, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => aux_sym_10718 (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 aux_sym_8244).mono fun s d n => d (.inl n),
      fun e e' => ⟨R (e, e'), r1 _, (aux_sym_8244 (.inr (e, e'))).mono
        fun s d => Eq.trans (congrArg (eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem aux_decl_297 [DecidableEq I] [DecidableEq A] (wd : aux_sym_3200) (al : auxDef_9491) (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_4323 : AuxNs3786.auxDef_8018) {c S D δ : ℕ} (K : AuxNs2220 c)
    {L : List (aux_sym_6047 I)} {y : (I → ℝ) → B → ℂ} (aux_sym_2778 : Continuous y) (y2 : y.Injective)
    (h1 : ∀ n d t, AnalyticAt ℂ (ψ n) (d, y t)) (F : ν → aux_sym_10302 I) (Q : N → MvPolynomial (A ⊕ ν) ℂ)
    (h2 : ∀ k, aux_sym_5576 L D (F k)) (h3 : ∀ n, (Q n).totalDegree ≤ δ)
    (h4 : ∀ n d t, eval (Sum.elim d fun k => F k t) (Q n) = 0 ↔ ψ n (d, y t) = 0) (D1 : 1 ≤ D) (hD : 2 * (δ * D) ≤ S)
    (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I)))) {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ)
    (hP : ∀ t ∈ P, (∀ n, ψ n (fun a => v t a, y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : aux_sym_8248 (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, aux_sym_1905 ψ (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  have mem : ∀ (L' : List (aux_sym_6047 (A ⊕ I))) (F' : ν → aux_sym_10302 (A ⊕ I)), (∀ k, aux_sym_5576 L' D (F' k)) →
      (∑ n, fun x : A ⊕ I → ℝ => ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F' k x) (Q n)‖ ^ 2) ∈ W L' ^ S :=
    fun L' F' h => sum_mem fun n _ => (al.1 _ L' 0 _).1 S hD (by
      have := ((h_step_3116 _ L' _ 0 _ 0).2.2.1 ((h_step_3116 _ L' D δ 0 0).2.2.2.1 _
        (Sum.elim (fun a (x : A ⊕ I → ℝ) => (x (.inl a) : ℂ)) F') (Q n) (by
          rintro (a | k)
          exacts [(h_step_3116 _ L' D 0 0 0).2.1 (fun x => x (.inl a)) ((al.1 _ L' 0 1).1 D D1 (by
            rw [pow_one]; exact Submodule.subset_span (.inl (.inr ⟨_, rfl⟩)))), h k]) (h3 n))).2.2.2.1
      convert this using 6 with x
      funext o; cases o <;> rfl)
  obtain ⟨G, hG⟩ : ∃ G : aux_sym_6047 (A ⊕ I), G = ∑ n, fun x : A ⊕ I → ℝ =>
    ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F k (x ∘ .inr)) (Q n)‖ ^ 2 := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0 := fun x => by
    rw [hG, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [h4]
  have aux_sym_9569 : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := aux_sym_4323 c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 (by simpa using (hP t ht).1),
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · exact hG ▸ mem _ (fun k x => F k (x ∘ .inr)) fun k =>
      ⟨(al.1 I L 0 D).2.2.1 _ _ _ (h2 k).1, (al.1 I L 0 D).2.2.1 _ _ _ (h2 k).2⟩
  · obtain ⟨H, a, b⟩ := aux_lem_23572 S _ (mem [] (fun k _ => F k (p ∘ .inr)) fun k => (h_step_3116 _ [] D 0 0 0).1 _)
    exact ⟨H, a, fun x => by rw [b, hG, aux_sym_9569, Finset.sum_apply, Finset.sum_apply]; rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2 a, _, rfl⟩
  · rw [aux_sym_9569] at d
    simpa using of_complex_analytic_lem_4 wd aux_sym_2778 y2 (fun n => h1 n _ _) (fun x => (g1 x).1) d

end

open aux_sym_9078 aux_sym_9078.aux_sym_5475 aux_sym_2832 Matrix
open aux_sym_3620 (E Le)

theorem complex_analytic_lem_115 {g r : ℕ} (z : complexDef_360 (g + r)) : AnalyticAt ℂ (fun z : complexDef_360 (g + r) => aux_sym_1184 (aux_sym_358 (sym z))) z :=
  analyticAt_pi_iff.2 fun _ => complex_analytic_lem_51 analyticAt_id _ _

theorem aux_lem_13387 {g r : ℕ} {T : aux_sym_3628 (g + r)} (h : T.IsSymm) : aux_sym_1184 (aux_sym_358 T) ∈ aux_sym_7103 g ↔ T ∈ aux_sym_10858 g r := by
  rw [aux_sym_7103, Set.mem_setOf_eq, aux_eq_lem_13595 (A := aux_sym_358 T) (h.submatrix _)]
  exact (and_iff_right h).symm

theorem analytic_lem (coe : AuxNs2224) (aux_sym_5636 : AuxNs1463) {g r : ℕ} (M : ℕ) {z : complexDef_360 (g + r)} (h : sym z ∈ aux_sym_10858 g r) (k : aux_sym_3063 g r M) :
    AnalyticAt ℂ (fun z => aux_sym_2832.co M (sym z) k) z := by
  have m : ∀ (n : ℕ) (e : Fin n → Fin (g + r)) (i : Fin n), AnalyticAt ℂ
      (fun z : complexDef_360 (g + r) => ((sym z).submatrix e (Fin.natAdd g) *ᵥ aux_sym_192 k.1) i) z := fun n e i =>
    Finset.analyticAt_fun_sum .univ fun j _ =>
      (complex_analytic_lem_51 analyticAt_id (e i) (Fin.natAdd g j)).mul (analyticAt_const (v := aux_sym_192 k.1 j))
  have a := fun a b => (aux_sym_5636 g 1 a b (fun _ => 1) (aux_sym_1184 (aux_sym_358 (sym z)), (2 * Real.pi * Complex.I : ℂ) • aux_sym_5578 (sym z) *ᵥ aux_sym_192 k.1)
    one_pos ⟨1, fun u => by simp⟩ ((aux_lem_13387 h.1).2 h)).1.comp_of_eq ((complex_analytic_lem_115 z).prod
      (analyticAt_pi_iff.2 fun i => (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ))).mul (m g (Fin.castAdd r) i))) rfl
  simp only [one_mul] at a
  rw [funext fun z => coe g r M (sym z) k (aux_eq_lem_10538 z)]
  exact (analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (m r (Fin.natAdd g) i)).div_const)).cexp.mul (analyticAt_const.mul (a _ _))

theorem aux_lem_7228 (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_4323 : AuxNs3786.auxDef_8018) (aux_sym_725 : aux_sym_8014) : aux_decl_950 := by
  classical
  intro good coe aux_sym_5636 aux_sym_5612 g M lv r R aux_sym_8806 δ e ι aux_sym_10140 β _ Y S v f Q he hY hf hQ hS hc
  obtain ⟨I, _, _, L, K, τ, s, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986⟩ := aux_sym_5612 g r M _ R (good _ M lv.aux_decl_289)
    ((aux_sym_3620.aux_le_lem_9176 (by norm_num) M).trans aux_sym_8806.1) aux_sym_8806.2
  obtain ⟨F, f1, f2⟩ := mvpoly_complex_eq_zero_lem_10 (Set.range f)
  obtain ⟨F', aux_sym_1323, aux_sym_1492⟩ := mvpoly_complex_eq_zero_lem_10 (Set.range Q)
  have h_step_33566 : aux_sym_3620.aux_sym_6058 (E 8 R) := (lv.aux_decl_868.mono ((aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1)).E 8
  have aux_sym_1136 : E 8 R ≤ E 9 R := aux_sym_3620.aux_le_lem_9176 (by norm_num) R
  generalize E 8 R = b at c1 c2 aux_sym_6317 aux_sym_4986 h_step_33566 aux_sym_1136
  generalize E 9 R = b' at hc aux_sym_1136
  obtain ⟨X, x1, aux_sym_9368, aux_sym_3929⟩ : ∃ X, δ + e + Fintype.card ι + b' ≤ X ∧ 2 * (δ * b) ≤ X ∧
      aux_sym_3620.aux_sym_8248 (Fintype.card ι + 14 + 11) X = aux_sym_3620.aux_sym_8248 (Fintype.card ι + 40) (δ + e + Fintype.card ι + b') :=
    ⟨aux_sym_3620.aux_sym_8248 15 _, aux_sym_3620.aux_le_lem_8309 _ _, (Le.mul Le.aux_sym_373 (Le.mul (j := 13) (Le.aux_decl_256 (by omega)) (Le.aux_decl_256 (by omega))))
      (h_step_33566.mono (by omega)), aux_sym_3620.aux_eq_lem_8616 _ _ _⟩
  have aux_sym_4960 : ∀ t, sym (aux_sym_1184 (τ t)) = τ t := fun t => aux_eq_lem_13595 (aux_sym_4544 t).1.1
  choose k aux_sym_3657 aux_sym_9236 using fun n : F => show ∃ k ≤ δ, n.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n.2
    exact hj ▸ (hf j).1
  choose! tt ht using fun p hp => aux_sym_6327 p (hS p hp).1
  obtain ⟨_, a1, _, a2, d, ζ, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421⟩ := aux_decl_297 (N := F ⊕ F')
    (ψ := Sum.elim (fun n z => eval (aux_sym_2832.co M (sym z.2)) n.1) fun n z => eval (Sum.elim z.1 (aux_sym_261 (sym z.2))) n.1)
    aux_lem_31006 AuxNs6402.A.aux_lem_12351 h_step_3116 aux_sym_4323 K (y := fun t => aux_sym_1184 (τ t)) (continuous_pi fun p => aux_sym_10146.matrix_elem _ _)
    (fun t t' h => aux_sym_10046 ((aux_sym_4960 t).symm.trans ((congrArg sym h).trans (aux_sym_4960 t')))) (by
      rintro (n | n) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          (analytic_lem coe aux_sym_5636 M ((aux_sym_4960 t).symm ▸ (aux_sym_4544 t).1) i).comp_of_eq analyticAt_snd rfl)
      · refine (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, complex_analytic_lem_51 analyticAt_snd _ _])
    (Sum.elim (fun i t => s t * aux_sym_2832.co M (τ t) i) fun (i : AuxNs119 (g + r)) t => τ t i.1 i.2)
    (Sum.elim (fun n => rename (.inr ∘ .inl) n.1) fun n => rename (Sum.map id .inr) n.1)
    (by rintro (i | i); exacts [aux_sym_4986 i, aux_sym_6317 _ _]) (by
      rintro (n | n) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (aux_sym_9236 n).totalDegree_le.trans (aux_sym_3657 n)
      · obtain ⟨j, hj⟩ := aux_sym_1323 n.2
        exact hj ▸ hQ j) (by
      rintro (n | n) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, aux_sym_4960]
      · exact (congrArg (· = 0) (aux_lem_5346 (aux_sym_9236 n) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (aux_sym_4544 t).2))
      · exact (congrArg (eval · n.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (le_trans (by norm_num) h_step_33566) aux_sym_9368 (c2 _ .inr X (by omega) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t)) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (n | n) <;> simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_4960] <;> rw [ht p hp]
      · obtain ⟨j, hj⟩ := f1 n.2
        exact hj ▸ (hS p hp).2.1 j
      · obtain ⟨j, hj⟩ := aux_sym_1323 n.2
        exact hj ▸ (hS p hp).2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)),
        ← aux_sym_3620.aux_eq_lem_5002, aux_sym_3929]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega)))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have s0 : sym (ζ 0) = p := by rw [aux_sym_8244, aux_sym_4960, ht p hp]
  obtain ⟨T, d', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940⟩ := aux_sym_2832.aux_sym_2962.aux_lem_10816 (d₀ := v q) (p := p)
    (Q := fun d T => T ∈ aux_sym_10858 g r ∧ (∀ k, eval (aux_sym_2832.co M T) (f k) = 0) ∧ ∀ l, eval (Sum.elim d (aux_sym_261 T)) (Q l) = 0)
    ⟨d, fun s => sym (ζ s), g1, complex_analytic_lem_51 g2, s0, by rw [aux_sym_10718, ht q hq], fun h => aux_sym_1654 (h.mono fun s e =>
      (aux_eq_lem_6860 (e.trans s0.symm)).trans aux_sym_8244), (aux_sym_4651.and (((complex_analytic_lem_115 _).comp g2).continuousAt.eventually_mem
        ((aux_sym_725 g).1.mem_nhds ((aux_lem_13387 (aux_eq_lem_10538 _)).2 (s0 ▸ (hS p hp).1.1))))).mono fun s h =>
          ⟨aux_eq_lem_10538 _, (aux_lem_13387 (aux_eq_lem_10538 _)).1 h.2, fun k => f2 _ (fun n => h.1 (.inl n)) _ ⟨k, rfl⟩,
            fun l => aux_sym_1492 _ (fun n => h.1 (.inr n)) _ ⟨l, rfl⟩⟩, aux_sym_421⟩ one_pos
  exact ⟨p, hp, q, hq, T, d', ⟨fun i => aux_sym_8407 i.1 i.2, fun t ht => (aux_sym_3940 t ht).2.2.1⟩, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226,
    fun t ht => (aux_sym_3940 t ht).2.2.2⟩

end AuxNs893.C.AuxNs539
