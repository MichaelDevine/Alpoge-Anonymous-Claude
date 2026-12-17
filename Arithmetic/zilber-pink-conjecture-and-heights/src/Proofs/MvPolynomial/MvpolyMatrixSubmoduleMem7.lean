import Proofs.IntermediateField.IntermediateFieldMvpolySubgroup2
import Proofs.Submodule.SubmoduleLinIndepSubgroupEq
import Proofs.MvPolynomial.MvpolySubgroupComplex6

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs6415.AuxNs3986
open aux_sym_6671 aux_sym_4729.K MvPolynomial aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_7188.K Function AuxNs6211 AuxNs6211.AuxNs674
open AuxNs6211.AuxNs4028 (aux_eq_lem_3391 aux_eq_lem_8152)
open AuxNs6332 (aux_sym_10149)
open AuxStruct23 (aux_sym_4778)
open aux_sym_10665 (aux_sym_364 aux_sym_120 auxDef_10560 subalgebraComplexDef_3)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
variable {D : AuxStruct54} {M w N m b : ℕ} {Γ : Subgroup (aux_sym_5527 D.n)} {u : aux_sym_3583 D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem aux_mem_lem_1463 (h : aux_sym_8690 D M w u Γ o) (i) : (u · o i) ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem aux_lem_13169 {η η' : aux_sym_3583 D.n ℝ → Fin m → ℂ} (h : aux_sym_6445.aux_sym_7591 D η ∧ (∀ i, (η · i) ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : aux_sym_6445.aux_sym_7591 D η')
    (f : ∀ i, (η' · i) ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w (η' · i)) : AuxNs2654 D Γ w η' := by
  have k (φ) (p : φ ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem aux_lem_3983 {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem aux_sym_8936 (cn : auxDef_10560) (aux_sym_6198 : subalgebraComplexDef_3) (lv : F.aux_sym_3085) : complexDef_381 := fun D M w d Γ le _ aux_sym_9982 dim sep => by
  have aux_sym_1524 : ∀ g : D.aux_sym_5807 M, auxDef_4889 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, aux_sym_5355, f, a, li, b⟩ := aux_lem_3983 D.X (fun φ => φ ∈ D.aux_sym_4913 ∧ aux_sym_4778 D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.aux_sym_5807 M)
  let φ : D.aux_sym_5807 M ⧸ H ≃ Fin (Γ.relIndex (D.aux_sym_5807 M)) := Nat.equivFinOfCardPos aux_sym_9982
  let U : D.aux_sym_5807 M → aux_sym_3583 D.n ℝ → Fin m → ℂ := fun g y i => aux_sym_120 D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.aux_sym_5807 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.aux_sym_5807 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, aux_sym_838, aux_sym_2364⟩ := sep _ (aux_sym_9938 (aux_sym_1524 g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.aux_sym_5807 M, aux_sym_120 D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, aux_sym_120, q _ (aux_sym_9938 (aux_sym_1524 x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := aux_sym_2364 _ (g⁻¹ * g').2 n
      rw [← aux_sym_10662, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', aux_sym_120, z, zero_div] at r
      exact div_ne_zero aux_sym_838 (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_1524 g'⁻¹) hy).1) r.symm
    · have := aux_eq_lem_8152 cn (a i).2 (δ := (g⁻¹ * g').1) e (aux_sym_1524 _) (aux_sym_1524 g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : aux_sym_3583 D.n ℝ → Fin (Γ.relIndex (D.aux_sym_5807 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.aux_sym_5807 M) q, aux_sym_8306 D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := aux_eq_lem_3391 cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (aux_sym_1524 γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have aux_sym_1403 : ∀ γ : D.aux_sym_5807 M, aux_sym_8306 D w u γ.1 (φ (1 : D.aux_sym_5807 M)) (φ (γ⁻¹ : D.aux_sym_5807 M)) := fun γ => by
    have := mv γ (φ (1 : D.aux_sym_5807 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.aux_sym_5807 M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show aux_sym_120 D (1 : D.aux_sym_5807 M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from L.aux_eq_lem_9070, aux_eq_lem_13875 cn hy, one_pow, div_one])
  suffices aux_sym_3836 : aux_sym_8690 D M w u Γ (φ (1 : D.aux_sym_5807 M)) from ⟨m, aux_sym_5355, u, _, aux_sym_3836, aux_lem_13169 ⟨li, a, b⟩ (by
    rw [aux_sym_6445.aux_sym_7591, show (fun i (y : D.X) => u y (φ (1 : D.aux_sym_5807 M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (aux_mem_lem_1463 aux_sym_3836)⟩
  refine ⟨⟨fun q i => ((aux_sym_6198 D).2.2 _ w _ (aux_sym_1524 _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.aux_sym_5807 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := aux_sym_1403 ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.aux_sym_5807 M)⁻¹ : D.aux_sym_5807 M) : D.aux_sym_5807 M ⧸ H) = (1 : D.aux_sym_5807 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (aux_sym_8275 cn (aux_sym_1524 ⟨γ, hγ⟩) aux_sym_4150).1) ((aux_sym_1403 ⟨γ, hγ⟩ _ aux_sym_4150).symm.trans (p _ aux_sym_4150))
    have := QuotientGroup.eq.1 (φ.injective (inj _ aux_sym_4150 e))
    rwa [inv_inv, mul_one] at this
  · have := aux_sym_1403 (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def aux_sym_10849 (Y : (κ → ℂ) → Prop) (c : aux_sym_5412 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (aux_sym_9551 c) = 0) → ∀ a, T (some a) = 0
theorem of_complex_card_lem (s : Sc) [aux_sym_5171 auxDef_12410 s] [aux_sym_2733 s (Fintype.card κ) 2] [aux_sym_2733 s d 2] {Y : (κ → ℂ) → Prop} (h : aux_sym_7604 (s.aux_sym_326 0) Y) [aux_sym_2733 s (Fintype.card μ) 3] :
    aux_sym_7604 (s.aux_sym_326 50) (aux_sym_10849 (μ := μ) (d := d) Y) := by
  have := (aux_sym_7622.aux_decl_157 (s := s) h).comp
  unfold aux_sym_10849
  exact aux_sym_10488 s 50
end
theorem exists_of_complex_option_lem (aux_sym_6351 : auxDef_6918) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (aux_sym_8675 : aux_sym_6058 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (aux_sym_7769 : aux_sym_7604 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, AuxNs378 Y j N (a i)) →
      ∃ i l, i ≠ l ∧ aux_sym_3322 Y j N (a i, a l)) {a : aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : AuxNs378 Y j N a ∧ aux_sym_10849 Y a) :
    ∃ a', (AuxNs378 Y j N a' ∧ aux_sym_10849 Y a') ∧ AuxNs30 (A 20 b) (aux_sym_9551 a') ∧ (aux_sym_3322 Y j N (a, a') ∨ aux_sym_3322 Y j N (a', a)) := by
  have e0 : (aux_sym_4813 aux_sym_8675).aux_sym_326 0 = b := rfl
  have nn : ∀ a i, a ≤ b → aux_sym_2733 (aux_sym_4813 aux_sym_8675) a i := fun a i h => ⟨(h.trans e0.ge).trans (aux_sym_4813 aux_sym_8675).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨aux_sym_5 _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) c 9 := ⟨t1.trans (aux_sym_5 _ _ _)⟩
  have l1 : Fintype.card (aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := aux_le_lem_3231 aux_sym_8675 _
  have aux_sym_1247 : N.factorial ^ c ≤ A 1 b := aux_le_lem_3231 aux_sym_8675 _
  have aux_sym_2187 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := aux_le_lem_3231 aux_sym_8675 _
  have d0 : aux_sym_7604 ((aux_sym_4813 aux_sym_8675).aux_sym_326 0) Y := P.aux_lem_13039 aux_sym_7769 e0.ge
  have d2 := P.aux_lem_13039 (of_card_lem_81 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (aux_sym_4813 aux_sym_8675) d0) (aux_le_lem_1210 aux_sym_8675 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.aux_lem_13039 (of_card_lem_36 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (aux_sym_4813 aux_sym_8675) d0) (aux_le_lem_1210 aux_sym_8675 50)
  have d3 := P.aux_lem_13039 (of_complex_card_lem (μ := Fin m) (d := N * (j + 1)) (aux_sym_4813 aux_sym_8675) d0) (aux_le_lem_1210 aux_sym_8675 50)
  obtain ⟨a', p, q, e⟩ := aux_sym_6351 _ (A 1 b) _ (fun a => AuxNs378 Y j N a ∧ aux_sym_10849 Y a) (aux_sym_3322 Y j N) (aux_sym_8675.trans (P.aux_le_lem_2368 1 b)) l1 aux_sym_1247
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, of_card_lem_56 (fun i => AuxNs924.aux_sym_8505 (q (i, ())) ((aux_sym_6445.aux_eq_lem_9196 9 1 b).trans_le (aux_sym_6445.aux_le_lem_6523 (by omega) b))) (aux_sym_2187.trans (aux_sym_6445.aux_le_lem_6523 (by omega) b)), e⟩
variable {r j d : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {c : aux_sym_5412 (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, aux_sym_3475 (aux_sym_9551 c) j (θ y) (u y))
include p
theorem aux_lem_23490 (n : aux_sym_10849 (· ∈ aux_sym_10149 D.X θ) c) : aux_sym_6445.aux_sym_7591 D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem aux_mem_lem_2261 (aux_sym_1028 : aux_sym_7188.complexDef_243) (aux_sym_3836 : aux_sym_8690 D M w u Γ o) (l : aux_sym_6445.aux_sym_7591 D (u · o)) : aux_sym_10849 (· ∈ aux_sym_10149 D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, ch⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  obtain ⟨y₀, m₀, aux_sym_9042⟩ := ch.aux_sym_9042 (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (aux_decl_241 D).sum_mem fun a _ => (aux_decl_241 D).smul_mem (aux_sym_3836.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((aux_lem_33431 (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (aux_sym_9551 c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (aux_sym_2778 m₀))))
  obtain ⟨γ, g, v⟩ := aux_sym_3836.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := aux_sym_9938 (aux_lem_7335 (inv_mem g)) y.2
  have t := v _ m
  rw [← aux_sym_10662, mul_inv_cancel, aux_sym_324] at t
  have := aux_sym_9042 q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] aux_sym_9551 A
theorem aux_sym_2668 (cn : auxDef_10560) (aux_sym_2358 : auxDef_13910) (aux_sym_1028 : aux_sym_7188.complexDef_243) (sym : auxDef_3028) (aux_sym_1508 : auxDef_13631) (aux_sym_6351 : auxDef_6918) : auxDef_2703 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b aux_sym_8675 l ge aux_sym_7769 aux_sym_3836 aux_sym_10261
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, aux_sym_7730 Φ x u → Injective u →
    ∀ u', aux_sym_7730 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((aux_sym_1508 _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := aux_decl_275 W sym aux_sym_3836.1 aux_sym_3836.2.1
  obtain ⟨T, t1, t2⟩ := AuxNs3530.finset_card_iff_lem_4 D.n b
  have aux_sym_6909 := aux_sym_6291 (j := j) (ν := Fin m) cn W aux_sym_2358 B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := exists_of_complex_option_lem (Y := (· ∈ aux_sym_10149 D.X θ)) aux_sym_6351 aux_sym_8675 l t1 aux_sym_7769 aux_sym_6909 ⟨g₀, aux_mem_lem_2261 p₀ aux_sym_1028 aux_sym_3836 aux_sym_10261.1⟩
  obtain ⟨u', o', h, v⟩ := aux_sym_3926 cn W aux_sym_2358 B.model.ne @pm aux_sym_1028 aux_sym_3836 p₀ gc.1 e
  exact ⟨aux_sym_9551 c, u', o', al, h, v, aux_lem_13169 ⟨aux_sym_10261.1, aux_sym_10261.2.1, fun φ q => aux_sym_10261.2.2 φ q.1 q.2⟩ (aux_lem_23490 v.1 gc.2) (aux_mem_lem_1463 h)⟩

end aux_sym_4729.AuxNs6415.AuxNs3986
