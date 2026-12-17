import Proofs.IntermediateField.IntermediateFieldMatrixRingHom4
import Proofs.Matrix.MatrixTraceSubmodule6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2152
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326)
open aux_sym_2902 (aux_lem_1067 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419)
open aux_sym_4504.K (aux_sym_10111)
variable {D : AuxStruct54} {n M N Q R p j : ℕ} {γ β : aux_sym_5527 D.n} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {U U' : aux_sym_5046 D.n ℤ}

def aux_sym_3535 (N : ℕ) (U : aux_sym_5046 D.n ℤ) : Prop := ∀ z : aux_sym_5046 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → aux_sym_2711 N (U * z) (z * U)
theorem complex_mem_lem_74 {z : aux_sym_5046 D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : aux_sym_2962.AuxNs4467.aux_sym_9224 D z) :
    aux_sym_3372 fun _ V => ∀ N (U : aux_sym_5046 D.n ℤ), aux_sym_3535 N U → ∀ i j, (aux_sym_7115 (aux_sym_2648 U) * z - z * aux_sym_7115 (aux_sym_2648 U) : aux_sym_5046 D.n ℂ) i j ∈ aux_sym_4569 V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => aux_sym_2902.aux_lt_lem_165 (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • aux_sym_7115 (aux_sym_2648 (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show aux_sym_2648 (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have aux_sym_4323 : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => aux_sym_4504.K.aux_lem_3805 (show aux_sym_2648 _ = aux_sym_2648 _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show aux_sym_2648 (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine of_prime_lem_133 (of_complex_lem_823 fun k => aux_mem_lem_463 (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := aux_sym_4014.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact aux_lem_28156 (h t) (aux_lem_8613 (k _ (aux_sym_4323 t)) i j)
def aux_sym_1951 (V : ValuationSubring ℂ) (N : ℕ) (U : aux_sym_5046 D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → aux_sym_2312 D x → ∃ x', (∀ i, x' i ∈ V) ∧ aux_sym_2312 D x' ∧
  ∀ i, (aux_sym_7115 (aux_sym_2648 U) *ᵥ x - x') i ∈ aux_sym_4569 V N
theorem aux_decl_411 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (D : AuxStruct54) : aux_sym_3372 fun _ V => ∀ N (U : aux_sym_5046 D.n ℤ), aux_sym_3535 N U → aux_sym_1951 V N U := by
  obtain ⟨e, aux_sym_1889, al, -⟩ := aux_sym_2 D
  have ce := (aux_sym_2962.AuxNs4467.aux_sym_119 aux_sym_1889).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine of_prime_lem_133 (aux_lem_9917 (complex_mem_lem_74 al ce) (of_complex_lem_823 fun q : _ × _ => aux_mem_lem_463 (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x aux_sym_8863 aux_sym_5653 => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.aux_eq_zero_lem_300 D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ aux_sym_135 (e.col k)) (g := 0) ?_ i
    rw [L.aux_eq_lem_10312, neg_eq_zero, ← mulVec_single_one]
    have := (aux_sym_1889.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact aux_sym_5653 y h
    | zero => rw [show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.aux_eq_zero_lem_1359, zero_mulVec]
    | add s t _ _ h h' => rw [show aux_sym_135 (s + t) = aux_sym_135 s + aux_sym_135 t from funext fun _ => Complex.ofReal_add _ _, L.aux_sym_5935, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show aux_sym_135 (s • t) = (s : ℂ) • aux_sym_135 t from funext fun _ => Complex.ofReal_mul _ _, L.aux_sym_8511, smul_mulVec, h, smul_zero])
  have aux_sym_1377 := aux_mem_lem_2276 (aux_mem_lem_1277 U) aux_sym_8863
  refine ⟨aux_sym_7115 (aux_sym_2648 U) *ᵥ x - e.map Complex.ofRealHom *ᵥ aux_sym_7115 (aux_sym_2648 U) *ᵥ x, fun i => sub_mem (aux_sym_1377 i) (aux_mem_lem_2276 (fun i k => b (i, k)) aux_sym_1377 i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), AuxStruct54.aux_sym_905, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ aux_sym_135 y = aux_sym_135 y from
      (L.eq_of_matrix_lem_759 e y).symm.trans (congrArg aux_sym_135 (aux_sym_1889.1 y h)), sub_self]
  · have := neg_mem (aux_mem_lem_793 (a N U c) aux_sym_8863 i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (aux_sym_7115 (aux_sym_2648 U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem aux_lem_18291 (c : aux_sym_1951 v.V (p ^ j) U) (A : aux_sym_5046 D.n ℤ) (h : aux_sym_10349 v D j (aux_sym_2648 γ.1) 1) : aux_sym_10349 v D j (aux_sym_2648 (A * γ.1 * U)) (aux_sym_2648 (A * U)) :=
  aux_sym_8342.2 fun x aux_sym_8863 aux_sym_5653 => by
    obtain ⟨x', a, b, e⟩ := c x aux_sym_8863 aux_sym_5653
    have := aux_mem_lem_329 (aux_mem_lem_1277 A) fun i => add_mem (sub_mem (aux_mem_lem_329 (aux_mem_lem_1277 γ.1) e i) (e i)) (aux_iff_lem_614.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem aux_lem_3537 {α β δ : aux_sym_5046 D.n ℚ} (a : aux_sym_10349 v D j α β) (b : aux_sym_10349 v D j β δ) : aux_sym_10349 v D j α δ := aux_sym_8342.2 fun x m c i => by
  simpa using add_mem (aux_sym_8342.1 a x m c i) (aux_sym_8342.1 b x m c i)
abbrev aux_sym_3459 (N : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem aux_iff_lem_417 {A B : aux_sym_5046 n ℤ} : aux_sym_2711 N A B ↔ aux_sym_3459 N A = aux_sym_3459 N B := aux_lem_1067
theorem aux_lem_707 {A B U U' : aux_sym_5046 n ℤ} (i : aux_sym_2711 N (U * U') 1) (c : aux_sym_2711 N (U * A) (B * U)) : aux_sym_2711 N B (U * A * U') := by
  rw [aux_iff_lem_417] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem aux_lem_29421 {A B U U' : aux_sym_5046 n ℤ} (i : aux_sym_2711 N (U * U') 1) (i' : aux_sym_2711 N (U' * U) 1) (c : aux_sym_2711 N (U * A) (B * U)) : aux_sym_2711 N (U' * B) (A * U') := by
  have := aux_lem_707 i c
  rw [aux_iff_lem_417] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem aux_lem_29948 {A B U U' : aux_sym_5046 n ℤ} (i : aux_sym_2711 N (U * U') 1) (c : aux_sym_2711 N (U * A) (B * U)) (a : aux_sym_2711 N A 1) : aux_sym_2711 N B 1 :=
  aux_lem_30736 (aux_lem_707 i c) (aux_lem_30736 (by simpa using aux_sym_6724 (aux_sym_6724 (aux_sym_6933 (A := U)) a) (aux_sym_6933 (A := U'))) i)
theorem aux_lem_27098 (d : N * p ^ j ∣ R) (i : aux_sym_2711 R (U * U') 1) (c : aux_sym_2711 R (U * γ.1) (β.1 * U)) (k : aux_sym_1951 v.V (p ^ j) U') (b : β ∈ D.aux_sym_5807 M)
    (a : γ ∈ aux_sym_326 v D N j) : β ∈ aux_sym_326 v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨aux_lem_26490 b (aux_lem_29948 (aux_sym_9260 d₁ i) (aux_sym_9260 d₁ c) (aux_sym_8451 a.1)),
    aux_lem_3537 (aux_sym_1059 (aux_sym_9260 d₂ (aux_lem_707 i c))) (aux_lem_3537 (aux_lem_18291 k U a.2) (map_one aux_sym_2648 ▸ aux_sym_1059 (aux_sym_9260 d₂ i)))⟩

variable {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {C : D.AuxNs171} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : aux_sym_3583 D.n ℝ}
  {u : ℕ → aux_sym_5046 D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem aux_mem_lem_149 (k : C.AuxNs1714 σ y y' u) (aux_sym_7579 : 0 < R) (aux_sym_7414 : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.aux_sym_5807 M) :
    ∃ β ∈ D.aux_sym_5807 M, aux_sym_2711 R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := aux_lem_419 D (auxDef_13783 C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (auxDef_13783 C).tot R σ y y' u aux_sym_7579 (aux_sym_7414.trans d) k _ (C.wf _ _ _ _ (l γ (aux_sym_10111 aux_sym_7414 h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (aux_sym_10111 aux_sym_7414 h) z v n
  have := aux_lem_30736 (aux_sym_6724 (aux_lem_4726 c) aux_sym_6933) (e R aux_sym_7579)
  exact ⟨β, aux_lem_26490 b (aux_lem_29948 (aux_sym_9260 d (wf.inv R aux_sym_7579).2) (aux_sym_9260 d this) (aux_sym_8451 h)), this⟩
theorem aux_sym_110 (aux_sym_1573 : auxDef_9884) (is : Is o 1 C M m) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (k : C.AuxNs1714 σ y y' u) (a : AuxStruct247 C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.aux_sym_5807 Q, o.mat g = aux_sym_3395 γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.aux_sym_5807 M) (hβ : β ∈ D.aux_sym_5807 M) (e : o.mat g = aux_sym_9587 γ)
    (e' : o.mat g' = aux_sym_9587 β) (c : aux_sym_2711 (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.aux_sym_35 A) (r' : T.ρ g f ∈ T.aux_sym_35 A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have aux_sym_4847 : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.aux_sym_7014 i t x).trans (by rw [pow_one])
  have aux_sym_5578 : ∀ {x x'}, T.aux_sym_8306 σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => aux_sym_961 m i g (le a), a.2.1]
  have aux_sym_5270 : ∀ x x' w, C.AuxNs1714 σ (o.pr x) (o.pr x') w → aux_sym_2711 (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.aux_sym_8306 σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.aux_sym_8220 x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((aux_sym_4847 s x' _).symm.trans ((aux_sym_5578 q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.aux_sym_2867 g (m.z i) x, aux_sym_961 m i g a]
  refine sub_eq_zero.1 ((aux_sym_1573 T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := aux_sym_2902.AuxStruct26.aux_mem_lem_1806 aux_lem_419 (T := auxDef_13783 C) k (Nat.mul_pos M0 q) (aux_sym_7414.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have aux_sym_7014 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [aux_sym_4847, ← aux_sym_5578 q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n aux_sym_7014
  rw [map_sub, T.aux_sym_2867, aux_sym_5270 _ _ w n b aux_sym_7014 f r, aux_sym_5270 (g • x) _ _ (by
    rw [aux_eq_lem_2915 e, aux_eq_lem_2915 e']; exact aux_lem_18143 ((aux_lem_419 _ (auxDef_13783 C) _ _ _ _ n).2.2.1 γ (aux_sym_10111 aux_sym_7414 hγ)).2 (aux_sym_10111 aux_sym_7414 hβ)) (by
      rw [aux_iff_lem_417] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((aux_sym_9676 is).2 ⟨_, hγ, e⟩), eg _ ((aux_sym_9676 is).2 ⟨_, hβ, e'⟩), aux_sym_7014]) _ r', T.aux_sym_2867, sub_self]

theorem aux_sym_10799 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_1573 : auxDef_9884) (aux_sym_6360 : coprimeDef_10) : coprimeDef_20 := fun D C M T o m M0 aux_sym_7414 is => by
  refine of_prime_lem_133 (aux_lem_9917 (aux_decl_411 aux_sym_2 D) (aux_sym_6360 D C M T o m M0 aux_sym_7414 is).2.1) fun p V hp _ ⟨cm, aux_sym_6360⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', aux_sym_966, -⟩ := aux_sym_6360 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (aux_lem_419 D (auxDef_13783 C) σ y y' u k).1
  have aux_sym_3759 := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have aux_sym_9284 : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 aux_sym_3759
  have aux_sym_7579 := Nat.mul_pos M0 aux_sym_9284
  have aux_sym_1945 : ∀ {σ y y' u} R, C.AuxNs1714 σ y y' u → 0 < R → p ^ j ∣ R → aux_sym_1951 V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => aux_sym_9260 d (aux_sym_3795 D C _ _ _ _ k z c R r)
  have aux_sym_10871 := fun {γ β g g' f} => aux_sym_110 (γ := γ) (β := β) (g := g) (g' := g') (f := f) aux_sym_1573 is M0 aux_sym_7414 k a aux_sym_9284
    (fun g γ h e => (l g).2 ⟨γ, aux_lem_22754 h, e⟩) aux_sym_966.2.1
  have fx : ∀ f, Ψ f ∈ T.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (aux_sym_9676 is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (aux_sym_9676 is).1 hg'
    obtain ⟨β, hβ, c⟩ := aux_mem_lem_149 k aux_sym_7579 aux_sym_7414 (Dvd.intro _ rfl) hγ
    obtain ⟨b, aux_sym_8738⟩ := aux_eq_lem_7718 o hβ
    have aux_sym_8675 := mul_mem (inv_mem hg') ((aux_sym_9676 is).2 ⟨β, hβ, aux_sym_8738⟩)
    obtain ⟨s, aux_sym_10768, w⟩ := aux_decl_321 (g := g'⁻¹ * b) aux_sym_966.1 aux_sym_966.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [aux_eq_lem_12397, ← aux_sym_10871 hγ hβ e aux_sym_8738 c r fun s a => by
        rw [← aux_eq_lem_12397, show s * g = g * (g⁻¹ * s * g) by group, aux_eq_lem_12397, r (g⁻¹ * s * g) (aux_sym_966.2.2.conj_mem' ⟨s, aux_sym_966.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← aux_eq_lem_12397, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (aux_sym_966.2.1 aux_sym_10768)) aux_sym_8675) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace aux_sym_10768 := (aux_sym_5324 (γ := t) l (by rw [map_mul, aux_sym_8738, aux_lem_16098, e', ← aux_lem_16098, ← map_mul, inv_mul_cancel_left])).1 aux_sym_10768
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.aux_sym_6375 _ _ aux_sym_7579 d).1
    replace c := aux_lem_30736 (aux_sym_6724 co aux_sym_6933) (aux_lem_30736 (aux_sym_9260 d c) (aux_sym_6724 aux_sym_6933 (aux_lem_4726 co)))
    rw [e, e', show aux_sym_3395 _ * aux_sym_9587 γ = aux_sym_2648 _ from (map_mul aux_sym_2648 _ _).symm, show aux_sym_9587 γ' * aux_sym_3395 _ = aux_sym_2648 _ from (map_mul aux_sym_2648 _ _).symm]
    refine ⟨?_, aux_lem_3537 (aux_sym_1059 (aux_sym_9260 (Dvd.intro_left _ rfl) c)) (aux_lem_18291 (aux_sym_1945 _ k aux_sym_3759 (Dvd.intro_left _ rfl)) γ'.1 aux_sym_10768.2)⟩
    choose Z aux_sym_5944 using aux_lem_30736 (aux_sym_9260 (Dvd.intro _ rfl) c) (aux_sym_6724 (aux_sym_6724 (aux_sym_6933 (A := γ'.1))
      (aux_sym_9260 (Dvd.intro_left _ rfl) (aux_sym_8451 aux_sym_10768.1))) aux_sym_6933)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.aux_sym_10587 f
    obtain ⟨A₂, o₂, f₂⟩ := T.aux_sym_10587 (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q aux_sym_9284
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := aux_sym_10111 (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := aux_mem_lem_149 k (Nat.mul_pos M0 q') aux_sym_7414 (Dvd.intro _ rfl) hM
    obtain ⟨b, aux_sym_8738⟩ := aux_eq_lem_7718 o hβ
    exact Ψ.injective ((aux_sym_110 aux_sym_1573 is M0 aux_sym_7414 k a q' (fun g γ h => hQ g γ (aux_sym_10111 (Dvd.intro _ rfl) h)) inf_le_left hM hβ e aux_sym_8738 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, aux_lem_27098 d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (aux_sym_1945 _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, aux_sym_8738⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := aux_sym_10111 (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := aux_mem_lem_149 k' aux_sym_7579 aux_sym_7414 (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := aux_eq_lem_7718 o hγ
    have := r g ((l g).2 ⟨γ, aux_lem_27098 (Dvd.intro_left _ rfl) (wf.inv _ aux_sym_7579).1 c (aux_sym_1945 _ k aux_sym_7579 ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← aux_sym_10871 hγ hM eg e (aux_lem_29421 (wf.inv _ aux_sym_7579).1 (wf.inv _ aux_sym_7579).2 c) r (this.symm ▸ r), this]
end aux_sym_6671.aux_sym_3000.aux_sym_2152
