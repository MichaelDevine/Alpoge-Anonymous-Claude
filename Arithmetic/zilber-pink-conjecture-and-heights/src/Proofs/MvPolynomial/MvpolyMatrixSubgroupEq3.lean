import Proofs.MvPolynomial.MvpolyMatrixSubmodule91

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_67.B
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.aux_sym_7922
open aux_sym_6671.AuxNs6506 (aeval_eq_of_mvpoly_lem_43)
open aux_sym_6671.AuxNs462.T (inv_mem')
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_sym_3395 aux_decl_38 aux_sym_360 AuxStruct76 auxDef_8790 aux_sym_5701 aux_sym_5458 aux_sym_326)
variable {T : aux_sym_6157} {D D' : AuxStruct54} {o : AuxNs895 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.AuxNs171} {m : T.aux_sym_6412} {x x' : T.X}
  {γ : aux_sym_5527 D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : aux_sym_360 p} {i : Fin (C.r 3)} {y y' : aux_sym_3583 D'.n ℝ} {F : aux_sym_3583 D'.n ℝ → ℂ}

theorem aux_sym_10744 {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (aux_decl_168 S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), aeval_eq_of_mvpoly_lem_43 h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem aux_mem_lem_2166 (k : γ ∈ D'.aux_sym_5807 (N * p ^ j)) : γ ∈ aux_sym_326 v D' N j := ⟨aux_sym_2902.aux_sym_10111 (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using aux_sym_8451 k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show aux_decl_38 (aux_sym_3395 γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem aux_lem_19389 {i'} (c : AuxStruct76 v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : AuxStruct76 v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (aux_sym_436 u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem aux_lem_32661 (p0 : 0 < N) (t : 3 ∣ N) (aux_sym_2926 : aux_sym_5701 v C N i F) (k : γ ∈ D'.aux_sym_5807 N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (aux_sym_47 γ y) = F y := by
  have q' : aux_sym_47 γ y ∈ D'.X := aux_eq_lem_2869 γ y ▸ (aux_exists_lem_302 k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, aux_sym_6612, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, aux_sym_2902.aux_sym_10111 t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := aux_sym_2926.2 y q n
  have := f _ q' (by simp [e', aux_sym_6612, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, aeval_eq_of_mvpoly_lem_43 a, aeval_eq_of_mvpoly_lem_43 b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem aux_exists_lem_479 (N) : ∃ A, AuxNs5727 o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.aux_sym_5807 N, α * o.mat g = aux_sym_3395 γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, aux_lem_6207 b d⟩⟩, 1, one_mem _, aux_lem_19186⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, aux_lem_25746 b⟩⟩, fun _ => Iff.rfl⟩
def subgroupDef_34 (S : Set (aux_sym_5527 D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = aux_sym_3395 γ.1 * α
variable (C)
def aux_sym_4578 : Prop := ∀ N A, 0 < N → 3 ∣ N → AuxNs5727 o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.aux_sym_235 (w + 1) (b I) ∧ b I ∈ T.aux_sym_35 A) ∧ (∀ x, aux_sym_8656 (fun I => T.ev x (b I)) (C.θ N (aux_sym_283 o α x))) ∧
    ∀ j, ∀ f ∈ T.aux_sym_35 A, T.aux_sym_235 ((w + 1) * j) f → ∃ P : MvPolynomial _ aux_sym_4014, P.IsHomogeneous j ∧ f = aeval b P
structure aux_sym_1951 (m : T.aux_sym_6412) (v : aux_sym_360 p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, aux_sym_10430 D D' d α
  aux_sym_5344 : aux_sym_4578 o α C
  aux_sym_1573 : AuxNs64.AuxStruct77 m v.V p
  dg : ∀ I, T.aux_sym_235 (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, aux_sym_8656 (fun I => T.ev x (b I)) (C.θ 3 (aux_sym_283 o α x))
  un : ∀ x, m.aux_sym_3628 v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  aux_sym_6690 : ∀ x, (∃ t : ℂˣ, m.aux_sym_3628 v.V (t • x)) ↔ auxDef_8790 v C (aux_sym_283 o α x)
variable {o α C}
theorem aux_lem_8070 (l : AuxNs5727 o α N A) : subgroupDef_34 o α (aux_sym_326 v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => aux_mem_lem_2166 (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : aux_sym_10430 D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem aux_lem_20389 (aux_sym_5344 : auxDef_13838) : aux_sym_4578 o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := aux_sym_5344 T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ aux_sym_10665.P.aux_sym_4150)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem complex_iff_lem_69 (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.aux_sym_3628 V (t • x)) ↔ ∃ j, aux_sym_283 o α x ∈ D'.X ∧ C.θ M (aux_sym_283 o α x) j ≠ 0 ∧
    (∀ l, C.θ M (aux_sym_283 o α x) l / C.θ M (aux_sym_283 o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (aux_sym_283 o α x) l / C.θ M (aux_sym_283 o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.aux_sym_7313
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← aux_sym_2531 t x]
    obtain ⟨j, n, u⟩ := ne_zero_of_complex_lem_82 V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (aux_lem_10371 (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (aux_iff_lem_218.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, aux_lem_10371 h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (of_complex_prod_lem_2 (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (aux_eq_lem_15989 (u' _) (prod_mem fun _ _ => u' _) (aux_eq_lem_15989 (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((of_complex_prod_lem_2 (v x)).aux_sym_82 j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (aux_sym_283 o α x) (I l) / C.θ M (aux_sym_283 o α x) j := fun I => by
      rw [aux_sym_4673, (of_complex_prod_lem_2 (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, aux_iff_lem_218.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem aux_exists_lem_47 (aux_sym_5344 : auxDef_13838) (h : aux_sym_10430 D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : aux_sym_360 p), AuxNs64.AuxStruct77 m v.V p →
    aux_sym_1951 o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.aux_sym_7313
  ⟨a, e, fun _ v aux_sym_1573 => ⟨⟨d, h⟩, aux_lem_20389 h three_pos dvd_rfl is aux_sym_5344, aux_sym_1573, fun _ => ⟨m.aux_sym_7014 _, m.aux_mem_lem_1810 _ _⟩, fun x => of_complex_prod_lem_2 (q x),
    fun _ k => e.symm.surjective.exists.1 (aux_eq_lem_11235 k), complex_iff_lem_69 h three_pos dvd_rfl is v.V⟩⟩
namespace aux_sym_1951
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : aux_sym_1951 o α C m v w b)
include c
theorem aux_eq_lem_2487 (k : m.aux_sym_3628 v.V x) (q : AuxStruct76 v C i (aux_sym_283 o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (aux_eq_lem_15989 (m.aux_mem_lem_930 k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem aux_exists_lem_305 (k : m.aux_sym_3628 v.V x) : ∃ i, AuxStruct76 v C i (aux_sym_283 o α x) := (c.aux_sym_6690 x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem aux_lem_24713 (k : m.aux_sym_3628 v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : AuxStruct76 v C i (aux_sym_283 o α x) := by
  obtain ⟨l, q⟩ := c.aux_exists_lem_305 k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.aux_eq_lem_2487 k q, one_mul, Fin.prod_const, map_pow] at this
  exact aux_lem_19389 q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem aux_eq_lem_15070 (q : AuxStruct76 v C i y) : ∃ x, aux_sym_283 o α x = y ∧ m.aux_sym_3628 v.V x :=
  let ⟨x, e⟩ := aux_eq_lem_13662 c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.aux_sym_6690 x).2 ⟨i, e ▸ q⟩
  ⟨_, (aux_sym_2531 t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem aux_eq_lem_1729 (l : AuxNs5727 o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.aux_sym_235 ((w + 1) * n) f) :
    ∃ F, aux_sym_5701 v C N i F ∧ ∀ x, F (aux_sym_283 o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := aux_sym_283 o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := aux_eq_lem_15367 h q
    simp only [eq_of_complex_lem_220 dg, eq_of_complex_lem_220 (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.aux_eq_lem_15070 q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (aux_mem_lem_769 r.1 k) (pow_mem (inv_mem' _ (c.aux_eq_lem_2487 r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.aux_sym_5344 N A p0 t0 l
  have u : b (fun _ => i) ∈ aux_sym_4831 A := (m.aux_sym_7997.1 (m.aux_le_lem_1756 le (c.dg _).2)).1
  obtain ⟨P, aux_sym_7635, aux_sym_4725⟩ := fl ((w + 1) * n) _ ((aux_sym_4831 A).mul_mem (m.aux_sym_7997.1 k).1 (pow_mem u (n * w'))) (by
    convert aux_lem_10103 dg (aux_lem_17953 (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, aux_sym_7167, aux_sym_4350⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert aux_lem_10103 (aux_lem_17953 (c.dg _).1 _) (aux_lem_17953 (c.dg _).1 _) using 1; ring)
  obtain ⟨P', aux_sym_5959, aux_sym_6145⟩ := aux_sym_10744 ℂ aux_sym_7635
  obtain ⟨Q', aux_sym_725, aux_sym_5151⟩ := aux_sym_10744 ℂ aux_sym_7167
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := aux_eq_lem_13662 h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).aux_sym_82 i).2 z)
    have aux_sym_8537 := aux_sym_6145 _ s _ hs
    have h_step_51152 := aux_sym_5151 _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at aux_sym_8537 h_step_51152
    rw [← aux_sym_4725, map_mul] at aux_sym_8537
    rw [← aux_sym_4350, map_mul, map_pow] at h_step_51152
    refine ⟨left_ne_zero_of_mul (h_step_51152 ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← aux_sym_8537, ← h_step_51152, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', aux_sym_5959, aux_sym_725, (this y q z).1, fun y q z => (this y q z).2⟩
theorem aux_sym_262 (aux_sym_2926 : aux_sym_5701 v C N i F) {S} (l : subgroupDef_34 o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (aux_sym_47 γ y) = F y) :
    aux_sym_6047 m v.V A (b fun _ => i) fun x => F (aux_sym_283 o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.aux_sym_5344 N _ p0 t0 (aux_exists_lem_479 o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [aux_sym_2531], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (aux_eq_lem_11813 r x)).trans (inv γ q _ (aux_lem_10371 h x) (((c.vr x).aux_sym_82 i).1 z)),
    fun x k u => aux_sym_2926.1 _ (c.aux_lem_24713 k u)⟩
  obtain ⟨n, P, Q, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := aux_sym_2926.2 _ (aux_lem_10371 h x) (((c.vr x).aux_sym_82 i).1 z)
  obtain ⟨l, aux_sym_7933⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (aux_lem_10371 (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (aux_sym_283 o α x)) P * (s x * C.θ N (aux_sym_283 o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← aeval_eq_of_mvpoly_lem_43 k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q aux_sym_4725).trans_ne (mul_ne_zero aux_sym_5959 (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ aux_sym_7933)))), fun x z =>
    Eq.trans (by rw [e x Q aux_sym_4725, ← mul_assoc, aux_sym_6145 _ (aux_lem_10371 h x) (((c.vr x).aux_sym_82 i).1 z)]) (e x P aux_sym_7635).symm⟩
variable (aux_sym_2620 : complexSumDef_27) (l : subgroupDef_34 o α (aux_sym_326 v D' N j) A) (le : A ≤ m.Γ) (aux_sym_4369 : m.aux_sym_9612 v.V A)
include l
omit t0 in
theorem aux_sym_60 : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, AuxNs5727 o α (N * p ^ j) B :=
  let ⟨B, q⟩ := aux_exists_lem_479 o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.aux_sym_1573.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left aux_mem_lem_2166)
  ⟨z, (T.up B (aux_mem_lem_319 c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem aux_lem_5527 (k : m.aux_sym_3628 v.V x) (k' : m.aux_sym_3628 v.V x') (q : aux_sym_5458 v C N j (aux_sym_283 o α x) (aux_sym_283 o α x')) : ∃ s s' : ℂˣ, m.aux_sym_2711 v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.aux_sym_60 p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.aux_sym_235 ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ aux_sym_8737 v.V := fun n f t dg => by
    obtain ⟨F, aux_sym_2926, e⟩ := c.aux_eq_lem_1729 (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.aux_sym_7997.2 ⟨fun g a => (m.aux_sym_7997.1 t).1 g (s a), (m.aux_sym_7997.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨aux_sym_2926.1 _ c1, aux_sym_2926.1 _ c2, q F aux_sym_2926 fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := aux_eq_lem_13662 c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← aux_eq_lem_11813 r, e, e, aux_eq_lem_15914 (m.aux_sym_7997.1 t).1 ((l g).2 ⟨γ, a, r⟩), aux_eq_lem_15914 (m.aux_mem_lem_2490 (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := aux_eq_lem_11235 k
  have z := m.aux_le_lem_1756 (V := v.V) le (m.aux_mem_lem_1810 _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ aux_lem_17953 (m.aux_sym_7014 n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.aux_eq_lem_2487 k' c2] using aux_eq_lem_2708 g (by simp [u, c.aux_eq_lem_2487 k c1]))
  refine ⟨(Units.mk0 _ (aux_sym_436 u))⁻¹, (Units.mk0 _ (aux_sym_436 u'))⁻¹, aux_lem_15925 (k.aux_sym_303 (by simp [u])) (k'.aux_sym_303 (by simp [u'])) fun e f t dg =>
    aux_mem_lem_2763 (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.aux_eq_lem_2487 k c1]) ?_⟩
  have := aux_sym_436 u
  have := aux_sym_436 u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert aux_lem_10103 dg (aux_lem_17953 (m.aux_sym_7014 n) _) using 1; ring) using 2 <;>
    simp only [eq_of_complex_lem_220 dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include aux_sym_2620 aux_sym_4369
theorem aux_lem_23106 (k : m.aux_sym_2711 v.V A x x') : aux_sym_5458 v C N j (aux_sym_283 o α x) (aux_sym_283 o α x') :=
  let ⟨i, q⟩ := c.aux_exists_lem_305 k.1; let ⟨p1, op, _⟩ := c.aux_sym_60 p0 l
  ⟨i, q, c.aux_lem_24713 k.2.1 (aux_eq_lem_2708 (aux_mem_lem_2293 k (m.aux_le_lem_1756 le (c.dg _).2)) (c.aux_eq_lem_2487 k.1 q)), fun _ aux_sym_2926 inv =>
    (aux_mem_lem_1966 aux_sym_2620 ⟨c.aux_sym_1573, op, le, aux_sym_4369⟩ (c.aux_sym_262 p1 (t0.mul_right _) aux_sym_2926 l inv) k.1 (c.aux_eq_lem_2487 k.1 q) k).2.2⟩
theorem complex_iff_lem_43 (x x') : aux_sym_5458 v C N j (aux_sym_283 o α x) (aux_sym_283 o α x') ↔ ∃ s s' : ℂˣ, m.aux_sym_2711 v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => aux_sym_2531 s x ▸ aux_sym_2531 s' x' ▸ c.aux_lem_23106 p0 t0 aux_sym_2620 l le aux_sym_4369 k⟩
  obtain ⟨t, k⟩ := (c.aux_sym_6690 x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.aux_sym_6690 x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.aux_lem_5527 p0 t0 l le k k' (by rwa [aux_sym_2531, aux_sym_2531])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end aux_sym_1951
theorem aux_le_lem_6668 (l₀ : AuxNs5727 o α M m.Γ) (t : M ∣ N) (l : subgroupDef_34 o α (aux_sym_326 v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => aux_sym_2902.aux_sym_10111 t q.1)
theorem aux_sym_10948 (aux_sym_5344 : auxDef_13838) (aux_sym_2620 : complexSumDef_27) : complexDef_137 := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ aux_sym_1573 p0 t0 l aux_sym_4369 =>
  let ⟨_, _, c⟩ := aux_exists_lem_47 aux_sym_5344 h is
  (c p v aux_sym_1573).complex_iff_lem_43 p0 t0 aux_sym_2620 (aux_lem_8070 l) (aux_le_lem_6668 is.aux_sym_5807 t0 (aux_lem_8070 (v := v) l)) aux_sym_4369

end aux_sym_6671.aux_sym_67.B
