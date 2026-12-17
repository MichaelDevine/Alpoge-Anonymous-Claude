import Proofs.Matrix.MatrixLinearMapComplexLe8
import Proofs.MvPolynomial.MvpolyMatrixComplex61
import Proofs.Matrix.MatrixSubmoduleLinIndepDefs
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs3530.AuxNs5833
open Matrix MvPolynomial aux_sym_6671 AuxNs475 Filter
open aux_sym_10665 (aux_decl_156)

section
variable {κ : Type} {r r' : ℕ}
theorem eventually_filter_of_mvpoly_lem_2 (P : MvPolynomial κ ℤ) : ∀ᶠ b : ℕ in atTop, aux_sym_1601 b P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, (eventually_all_finset P.support).2 fun m _ => nz |P.coeff m|] with b l h
  refine ⟨l, fun m => by_cases (h m) fun k => ?_⟩
  rw [notMem_support_iff.1 k, abs_zero]
  exact b.cast_nonneg
theorem eventually_filter_of_mvpoly_lem_3 {s : ℕ} {ζ : V s} {Q : MvPolynomial κ ℂ} (h : ∀ m ∈ Q.support, Q.coeff m ∈ Set.range ζ) : ∀ᶠ b in atTop, aux_sym_4942 ζ b Q := by
  obtain ⟨P, e⟩ : Q ∈ (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).range := by
    rw [Q.as_sum]
    refine sum_mem fun m k => ?_
    obtain ⟨i, e⟩ := h m k
    rw [monomial_eq, ← e, Finsupp.prod]
    exact mul_mem ((AlgHom.mem_range _).2 ⟨X (.inl i), aeval_X _ _⟩)
      (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ((AlgHom.mem_range _).2 ⟨X (Sum.inr j), aeval_X _ _⟩) _)
  exact (eventually_filter_of_mvpoly_lem_2 P).mono fun b u => ⟨P, u, e.symm⟩
theorem aux_sym_818 {𝒬 : Set (MvPolynomial κ ℂ)} (f : 𝒬.Finite) : ∃ Z : Set ℂ, Z.Finite ∧
    ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, ∀ Q ∈ 𝒬, aux_sym_4942 ζ b Q :=
  ⟨⋃ Q ∈ 𝒬, (fun m => Q.coeff m) '' Q.support, f.biUnion fun Q _ => Q.support.finite_toSet.image _, fun _ _ h =>
    (eventually_all_finite f).2 fun _ k => eventually_filter_of_mvpoly_lem_3 fun m u => h (Set.mem_biUnion k ⟨m, u, rfl⟩)⟩
def AuxNs200 (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, (∀ x ∈ S, eval x Q = 0) → eval p' Q = 0) → (∀ i, p i ≠ 0 → p' i ≠ 0) → p' ∈ S
theorem aux_sym_5058 {S : Set (V r)} (h : AuxNs200 S) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, AuxNs4390 ζ b S := by
  obtain ⟨G, e⟩ := IsNoetherian.noetherian (⨅ x ∈ S, RingHom.ker (eval x) : Ideal (MvPolynomial (Fin r) ℂ))
  obtain ⟨Z, f, k⟩ := aux_sym_818 (G.finite_toSet.union (Set.finite_range (X : Fin r → MvPolynomial (Fin r) ℂ)))
  have m : ∀ Q, Q ∈ Submodule.span (MvPolynomial (Fin r) ℂ) (G : Set (MvPolynomial (Fin r) ℂ)) ↔ ∀ x ∈ S, eval x Q = 0 := fun Q => by
    rw [e]
    simp only [Submodule.mem_iInf, RingHom.mem_ker]
  refine ⟨Z, f, fun s ζ u => (k s ζ u).mono fun b v p w p' q => h p w p' (fun Q z => ?_) fun i n z => n ?_⟩
  · exact (Submodule.span_le (p := RingHom.ker (eval p'))).2
      (fun g t => (q g (v g (.inl t))).1 ((m g).1 (Submodule.subset_span t) p w)) ((m Q).2 z)
  · simpa [z] using q _ (v _ (.inr ⟨i, rfl⟩))
theorem aux_decl_381 [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  obtain ⟨ι, _, c, a, e⟩ := aux_sym_2902.AuxNs2664.aux_sym_1319 h
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
theorem aux_sym_5656 (v : V r) (v' : V r') (Q : MvPolynomial (Fin r') ℂ) : eval (Fin.append v v') (rename (Fin.natAdd r) Q) = eval v' Q := by
  rw [eval_rename]
  exact congrArg (eval · Q) (funext (Fin.append_right v v'))
theorem aux_sym_23 {A : Type} {Y : Set A} {θ : A → V r} {θ' : A → V r'} {𝒯 h_step_53088} {k j : ℕ} (m : aux_sym_9078.F.AuxNs400 Y θ 𝒯) (m' : aux_sym_9078.F.AuxNs400 Y θ' h_step_53088)
    {P : Fin r → Fin r → MvPolynomial (Fin r') ℂ} (h : ∀ a c, (P a c).IsHomogeneous k)
    (h' : ∀ a c, ∀ y ∈ Y, θ y a ^ j * θ y c = eval (θ' y) (P a c)) : AuxNs200 {p | ∃ u u', complexDef_366 Y θ θ' (u, u') ∧ p = Fin.append u u'} := by
  rintro _ ⟨u, u', ⟨y, hy, s, s', s0, h_step_51066, e⟩, rfl⟩ p' z n
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨v, v', rfl⟩ : ∃ v v', p' = Fin.append v v' := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  have aux_sym_1545 : ∀ i, θ y i ≠ 0 → v i ≠ 0 := fun i h => by simpa using n (Fin.castAdd _ i) (by simpa [s0] using h)
  have aux_sym_10648 : ∀ i, θ' y i ≠ 0 → v' i ≠ 0 := fun i h => by simpa using n (Fin.natAdd _ i) (by simpa [h_step_51066] using h)
  have ev : ∀ x ∈ Y, ∀ (w : V r) (t : ℂ) a c, eval (Fin.append w (t • θ' x)) (rename (Fin.natAdd r) (P a c)) =
      t ^ k * (θ x a ^ j * θ x c) := fun x hx w t a c => by rw [aux_sym_5656, aux_decl_381 (h a c), h' a c x hx]
  obtain ⟨y', hy', t, t0, rfl⟩ := m'.image v' (Function.ne_iff.2 ((Function.ne_iff.1 (m'.ne y hy)).imp aux_sym_10648))
    ((m'.aux_sym_4076 y hy).imp fun T h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun i k => aux_sym_10648 i (Finset.prod_ne_zero_iff.1 h.2 i k)⟩)
    fun l Q q w => (aux_sym_5656 v _ _).symm.trans (z _ (by
      rintro _ ⟨_, _, ⟨x, hx, a, a', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [aux_sym_5656, aux_decl_381 q, w x hx, mul_zero]))
  obtain ⟨a, ha : θ y' a ≠ 0⟩ := Function.ne_iff.1 (m.ne y' hy')
  have q : ∀ c, v c = v a / θ y' a * θ y' c := fun c => by
    have := z (X (Fin.castAdd r' c) * rename (Fin.natAdd r) (P a a) - X (Fin.castAdd r' a) * rename (Fin.natAdd r) (P a c)) (by
      rintro _ ⟨_, _, ⟨x, hx, b, b', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [map_sub, map_mul, eval_X, Fin.append_left, ev x hx, Pi.smul_apply, smul_eq_mul]
      ring)
    simp only [map_sub, map_mul, eval_X, Fin.append_left, ev y' hy'] at this
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k t0) (pow_ne_zero j ha)) (by linear_combination this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (m.ne y hy)
  exact ⟨v, _, ⟨y', hy', v a / θ y' a, t, fun n0 => aux_sym_1545 i hi ((q i).trans (by rw [n0, zero_mul])), t0, Prod.ext (funext q) rfl⟩, rfl⟩
end

theorem aux_lem_805 {ε η B J g T φ E : ℝ} {k j : ℕ} (aux_sym_3336 : 0 < j) (ε0 : 0 < ε) (aux_sym_5940 : 0 < η) (aux_sym_9461 : 0 ≤ J) (aux_sym_6713 : 0 ≤ g) (h1 : ε * J ^ j ≤ φ)
    (h2 : φ ^ k ≤ B * T ^ j) (h3 : η ≤ g * J ^ 2) (aux_sym_10280 : 1 ≤ E) (E2 : B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)) ≤ E) :
    1 ≤ E * (T ^ 2 * g ^ k) := by
  have n0 : 0 ≤ T ^ 2 * g ^ k := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with l | l
  · exact one_le_mul_of_one_le_of_one_le aux_sym_10280 l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E2 n0)
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc _ ≤ (ε ^ k) ^ 2 * (g * J ^ 2) ^ (k * j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_5940.le h3 _) (sq_nonneg _)
    _ = ((ε * J ^ j) ^ k) ^ 2 * g ^ (k * j) := by ring
    _ ≤ (B * T ^ j) ^ 2 * g ^ (k * j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2) (by positivity)
    _ = B ^ 2 * (T ^ 2 * g ^ k) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one n0 l aux_sym_3336.ne') (sq_nonneg _)
variable {D : AuxStruct54} {M k r : ℕ} {θ : aux_sym_3583 D.n ℝ → V r}
theorem aux_lem_8884 {a a' f} (h : D.AuxStruct153 M a f) (e : a = a') : D.AuxStruct153 M a' f := e ▸ h
theorem aux_lem_24323 (w : AuxStruct23.aux_sym_7418 D M θ k) (i) : D.AuxStruct153 M k (θ · i) :=
  aux_lem_8884 ((w.2 1 _).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩) (mul_one k)
theorem aux_lem_173 (aux_sym_9982 : AuxStruct23.auxDef_13616) (M0 : 0 < M) : ∀ᶠ b in atTop, ∀ γ ∈ D.aux_sym_5807 3, ∃ t, aux_sym_4990 b t ∧ t⁻¹ * γ ∈ D.aux_sym_5807 M := by
  have := ((aux_sym_9982 D).1 M M0).2
  filter_upwards [eventually_all.2 fun q : D.aux_sym_5807 1 ⧸ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1) => eventually_all.2 fun i => eventually_all.2 fun j =>
    (nz |q.out.1.1 i j|).and (nz |q.out.1⁻¹.1 i j|)] with b h γ m
  exact ⟨_, h _, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
    (QuotientGroup.mk ⟨γ, ((aux_sym_9982 D).1 3 three_pos).1 m⟩ : D.aux_sym_5807 1 ⧸ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1))))⟩
variable (cn : aux_sym_10665.auxDef_10560) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3)
include cn h_step_5116
theorem aux_sym_1945 (w : AuxStruct23.aux_sym_7418 D M θ k) (a : D.AuxNs3719) (h : ∃ j f, 0 < j ∧ D.AuxStruct153 M j f ∧ aux_sym_10665.AuxNs1402 a j f) :
    ∀ᶠ E : ℝ in atTop, ∀ y ∈ a.set, 1 ≤ E * (‖θ y‖ ^ 2 * aux_decl_156 D y ^ k) := by
  obtain ⟨j, f, aux_sym_3336, aux_sym_4243, ε, ε0, lo⟩ := h
  obtain ⟨P, p, e⟩ := (w.2 j _).1 (aux_lem_8884 (aux_sym_10665.Y.aux_sym_7250 h_step_5116 aux_sym_4243 k) (mul_comm j k))
  obtain ⟨B, -, hB⟩ := aux_sym_2902.AuxNs2664.aux_sym_4440 p
  obtain ⟨R, hR⟩ := a.aux_sym_1588.1.isBounded.exists_norm_le
  obtain ⟨η, aux_sym_5940, -, hη⟩ := Z.aux_sym_9554.norm_le_lem_326 cn D R
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)))] with E aux_sym_10280 E2
  rintro y ⟨t, t0, x, hx, tr⟩
  have im : ∀ j, 0 ≤ (Complex.I * t j).im := fun j => by simpa using t0 j
  exact aux_lem_805 aux_sym_3336 ε0 aux_sym_5940 (norm_nonneg _) (norm_nonneg _) (lo x hx _ y im tr) (((norm_pow _ _).symm.trans (congrArg _ (e y tr.1))).trans_le (hB _))
    ((hη x (a.aux_sym_1588.2 hx) (hR x hx)).trans (aux_sym_10665.Y.low L.aux_lem_11768 a cn im (a.aux_sym_1588.2 hx) tr)) aux_sym_10280 E2
theorem aux_decl_299 (bp : aux_sym_10665.auxDef_6114) (aux_sym_3555 : aux_sym_6671.auxDef_12687) (w : AuxStruct23.aux_sym_7418 D 3 θ k) : ∃ E : ℝ, ∀ y ∈ D.X, 1 ≤ E * ‖θ y‖ := by
  obtain ⟨c, PP, c0, red⟩ := aux_sym_3555 D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  choose 𝒞 fin aux_sym_5928 lo using fun P => bp D 3 P c ⊤ D.y₀ three_pos c0 ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
  obtain ⟨E, aux_sym_10280, hE⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_all_finset PP).2 fun P _ =>
    (eventually_all_finite (fin P)).2 fun a m => aux_sym_1945 cn h_step_5116 w a (lo P a m).2.2)).exists
  refine ⟨E, fun y m => ?_⟩
  obtain ⟨γ, p, P, q, u⟩ := red y m
  obtain ⟨a, v, v'⟩ := aux_sym_5928 P _ ⟨u.1, L.aux_lem_29828⟩ u
  have e : ‖θ (aux_sym_47 γ y)‖ ^ 2 * aux_decl_156 D (aux_sym_47 γ y) ^ k = ‖θ y‖ ^ 2 * aux_decl_156 D y ^ k := by
    rw [show θ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k • θ y from funext fun i => (aux_lem_24323 w i).2 γ p y m, ← (aux_sym_10665.P.aux_sym_8275 cn (Z.aux_sym_9554.aux_decl_416 p) m).2.2,
      norm_smul, norm_pow]
    ring
  refine le_of_sq_le_sq ((one_pow 2).trans_le ((hE P q a v _ v').trans ?_)) (by positivity)
  rw [e, mul_pow]
  exact mul_le_mul (le_self_pow₀ aux_sym_10280 two_ne_zero) (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (g y m).1.le k)) (sq_nonneg _)

theorem aux_lem_29097 (bp : aux_sym_10665.auxDef_6114) (aux_sym_3555 : aux_sym_6671.auxDef_12687) (wr : aux_sym_298.complexDef_385) (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_2765 : H.aux_sym_9774) (ge : auxDef_12761) : auxDef_8044 := fun D C M M0 d => by
  obtain ⟨K, g⟩ := ge D
  have aux_sym_5404 := (C.base 3 three_pos dvd_rfl).1
  have bM := (C.base M M0 d).1
  have lv : D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := Subgroup.closure_mono fun _ u => ⟨u.1, fun i l => (Int.natCast_dvd_natCast.2 d).trans (u.2 i l)⟩
  obtain ⟨k, w⟩ := aux_sym_5404.full
  obtain ⟨k', aux_sym_5270, w'⟩ := bM.full
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_5270.ne'
  choose Q hq eq using fun J : Fin (K.N + 1) → Fin (C.r 3) => (w.2 (k * (K.N + 1) + 1) _).1 (aux_lem_8884 (aux_sym_10665.Y.aux_sym_7250 h_step_5116
    (wr D K.toAuxStruct68 3 k (fun i x => C.θ 3 x (J i)) fun i => aux_lem_24323 w (J i)) k) (by ring))
  choose P hp aux_sym_2 using fun a c => (w' k fun y => C.θ 3 y a ^ j * C.θ 3 y c).1 (aux_lem_8884 (M := M) (a := k * (j + 1)) (And.imp_right
    (fun h γ m => h γ (lv m))
      ((w.2 (j + 1) _).2 ⟨X a ^ j * X c, (isHomogeneous_X_pow a j).mul (isHomogeneous_X _ _), fun _ _ => by simp⟩)) (mul_comm _ _))
  obtain ⟨Z, f, z⟩ := aux_sym_818 (Set.finite_range Q)
  obtain ⟨Z', f', z'⟩ := aux_sym_5058 (aux_sym_23 aux_sym_5404.model bM.model hp aux_sym_2)
  obtain ⟨s, ζ, -, e⟩ := (f.union f').fin_param
  obtain ⟨B, n, -, up⟩ := aux_sym_6671.Z.aux_sym_9554.aux_lem_30049 aux_sym_5404.aux_sym_5811
  obtain ⟨E, lo⟩ := aux_decl_299 cn h_step_5116 bp aux_sym_3555 w
  obtain ⟨c, hc⟩ := aux_sym_2765 D C
  refine ⟨K, s, ζ, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [g, eventually_ge_atTop M, eventually_ge_atTop (C.r 3), eventually_ge_atTop (C.r M), eventually_ge_atTop k,
    z s ζ (Set.subset_union_left.trans e.ge), z' s ζ (Set.subset_union_right.trans e.ge), ev (n := D.n) B n, ev (n := D.n) E 0, aux_sym_10648 c,
    aux_lem_173 (D := D) aux_sym_9982 M0] with b g l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 z z' u1 aux_sym_8753 aux_sym_10939 co
  exact ⟨⟨g.1.aux_sym_10448.1, g.1.aux_sym_10448.2, ⟨M0, d, l1⟩, aux_sym_1247, aux_sym_2187, g.2⟩, ⟨k, aux_sym_3490, w, 1, Q, by rw [norm_one, mul_one]; exact Nat.one_le_cast.2 (M0.trans_le l1),
    fun J => ⟨hq J, z _ ⟨J, rfl⟩, fun y m => (eq J y m).trans (one_mul _).symm⟩⟩, ⟨fun y m => ⟨(up y m).trans (u1 y), (lo y m).trans
      (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by rw [pow_zero, mul_one]) (aux_sym_8753 y)) (norm_nonneg _))⟩, fun y m Y aux_sym_3415 h =>
        (hc y m Y aux_sym_3415 h).imp fun γ v => ⟨v.1, v.2.trans (mul_le_mul_of_nonneg_right aux_sym_10939 (by positivity))⟩⟩, co, z'⟩

end aux_sym_4729.AuxNs3530.AuxNs5833
