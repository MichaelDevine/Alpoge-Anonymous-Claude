import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.Matrix.MatrixDetZmod22
import Proofs.NumberField.NumberFieldMatrixDetEq21
import Proofs.Matrix.MatrixDetSubmoduleIff7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_9728.X
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_7990
open Z.AuxNs34 (aux_sym_10380 aux_sym_7081 aux_mem_lem_2426 aux_lem_24660 aux_lem_10051 aux_sym_8451 aux_lem_29948 aux_eq_lem_12967)
open W (aux_sym_8415 auxDef_194 auxDef_2239 aux_sym_816)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 aux_eq_lem_2951 aux_sym_9457)

theorem aux_sym_6437 {W : Type} [AddCommGroup W] [Module ℚ W] (Λ : AddSubgroup W) (den : ∀ u, ∃ d : ℚ, d ≠ 0 ∧ d • u ∈ Λ)
    (sep : ∀ u, (∀ k : ℕ, (3 : ℚ)⁻¹ ^ k • u ∈ Λ) → u = 0) (ω : W) (c : Module.End ℚ W) (h : ∀ a ∈ Λ, ∃ b ∈ Λ, c a = a + 9 • b)
    (m : ℕ) (m0 : 0 < m) (e : (c ^ m) ω = ω) : c ω = ω := by
  have aux_sym_9569 : ∀ i, ∀ a ∈ Λ, ∃ b ∈ Λ, (c ^ i) a = a + 9 • b := fun i a ha => by
    induction i with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ i ih =>
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := ih
      obtain ⟨b', aux_sym_5404, aux_sym_9087⟩ := h _ (add_mem ha (nsmul_mem aux_sym_8407 9))
      exact ⟨b + b', add_mem aux_sym_8407 aux_sym_5404, by rw [pow_succ', Module.End.mul_apply, aux_sym_6691, aux_sym_9087, smul_add, add_assoc]⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain rfl | m1 := eq_or_ne m 1
  · simpa using e
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd m1
  have m0' := Nat.pos_of_mul_pos_left m0
  refine ih m (lt_mul_of_one_lt_left m0' hq.one_lt) m0' (sub_eq_zero.1 ?_)
  have s : ∑ i ∈ Finset.range q, (c ^ (m * i)) ((c ^ m) ω - ω) = 0 := by
    have := congrArg (· ω) (geom_sum_mul (c ^ m) q)
    simpa [← pow_mul, mul_comm m q, e, LinearMap.sum_apply, -map_sub] using this
  generalize (c ^ m) ω - ω = u at s
  obtain ⟨d, d0, d1⟩ := den u
  refine (smul_eq_zero_iff_right d0).1 (sep _ fun k => ?_)
  induction k with
  | zero => simpa using d1
  | succ k aux_sym_10199 =>
    rw [pow_succ', mul_smul]
    replace s := congrArg ((3 : ℚ)⁻¹ ^ k • d • ·) s
    simp only [Finset.smul_sum, ← map_smul, smul_zero] at s
    generalize (3 : ℚ)⁻¹ ^ k • d • u = v at s aux_sym_10199
    choose b aux_sym_8407 aux_sym_6691 using fun i => aux_sym_9569 (m * i) v aux_sym_10199
    simp only [aux_sym_6691, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.smul_sum] at s
    have B := sum_mem fun i (_ : i ∈ Finset.range q) => aux_sym_8407 i
    generalize ∑ i ∈ Finset.range q, b i = B' at s B
    obtain rfl | n := eq_or_ne q 3
    · convert neg_mem B using 1
      linear_combination (norm := module) (9 : ℚ)⁻¹ • s
    obtain ⟨x, y, z⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq Nat.prime_three).2 n)
    have : (3 : ℚ) • (y • v - (3 * x) • B') = (x * q + y * (3 : ℕ)) • v := by linear_combination (norm := module) (-x) • s
    rw [z, one_smul] at this
    rw [← this, inv_smul_smul₀ three_ne_zero]
    exact sub_mem (zsmul_mem aux_sym_10199 y) (zsmul_mem B _)
variable {D₀ D : AuxStruct54} {α : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p i j M Y : ℕ} {g₀ g₁ S : aux_sym_5046 D₀.n ℚ} {g g' : aux_sym_5046 D.n ℚ}
theorem aux_sym_2757 (s : auxDef_194 D₀) (a : aux_sym_10576 D₀.L g₀) (e : g₀ * g₁ = 1) (c : p.Coprime 3) (h1 : p ^ j • g₁ ∈ aux_sym_10380 _) (hS : S ∈ aux_sym_10380 _)
    (h : p ^ i • (g₀ - 1) = 9 • S) : ∀ ω ∈ auxDef_2239 D₀, ω * g₀ = g₀ * ω := fun ω w => by
  have e' := mul_eq_one_comm.1 e
  have p0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at c)
  let u : (aux_sym_5046 D₀.n ℚ)ˣ := ⟨g₀, g₁, e, e'⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : aux_sym_5046 D₀.n ℚ ≃ₐ[ℚ] aux_sym_5046 D₀.n ℚ, ∀ A, τ A = g₀ * A * g₁ :=
    ⟨MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct u), fun _ => rfl⟩
  have mem : ∀ k, τ^[k] ω ∈ aux_decl_138 D₀.L ℚ ∧ Polynomial.aeval (τ^[k] ω) ω.charpoly = 0 := fun k => by
    induction k with
    | zero => exact ⟨aux_sym_3892.2 w, aeval_self_charpoly ω⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.aeval_algHom_apply τ, ih.2, map_zero, hτ]
      refine ⟨aux_sym_3892.2 fun x => ?_, rfl⟩
      rw [mul_assoc, a.aux_decl_130 e, ← mul_assoc, mul_assoc g₀, aux_sym_3892.1 ih.1, ← mul_assoc, a, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
  letI : CommRing (aux_decl_138 D₀.L ℚ) := { (inferInstance : Ring (aux_decl_138 D₀.L ℚ)) with mul_comm a b := Subtype.ext (aux_eq_lem_2951 D₀.mem a.2 b.2) }
  nontriviality (aux_sym_5046 D₀.n ℚ)
  haveI : NoZeroDivisors (aux_decl_138 D₀.L ℚ) := ⟨fun {x y} z => or_iff_not_imp_right.2 fun n => by
    obtain ⟨b, -, hb⟩ := aux_sym_9457 s y.2 fun o => n (Subtype.ext o)
    exact Subtype.ext ((mul_one _).symm.trans (by rw [← hb, ← mul_assoc, show x.1 * y.1 = 0 from congrArg Subtype.val z, zero_mul]; rfl))⟩
  haveI := NoZeroDivisors.to_isDomain (aux_decl_138 D₀.L ℚ)
  obtain ⟨k, l, lt, z⟩ := (ω.charpoly.rootSet_finite (aux_decl_138 D₀.L ℚ)).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => ⟨_, (mem k).1⟩) fun k => Polynomial.mem_rootSet'.2 ⟨(ω.charpoly_monic.map _).ne_zero,
      Subtype.ext ((Polynomial.aeval_algHom_apply (aux_decl_138 D₀.L ℚ).val _ _).symm.trans (mem k).2)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  replace z : τ^[k] ω = τ^[k] (τ^[m + 1] ω) := (congrArg Subtype.val z).trans (Function.iterate_add_apply τ k (m + 1) ω)
  let Λ : AddSubgroup (aux_sym_5046 D₀.n ℚ) :=
    { carrier := {A | ∃ k : ℕ, p ^ k • A ∈ aux_sym_10380 _}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by
        rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm]; exact add_mem (nsmul_mem a _) (nsmul_mem b _)⟩
      neg_mem' := fun ⟨k, a⟩ => ⟨k, by rw [smul_neg]; exact neg_mem a⟩ }
  have := aux_sym_6437 Λ (fun A => ?_) (fun A o => ?_) ω τ.toLinearMap (fun A ⟨k, o⟩ => ⟨((p : ℚ) ^ i)⁻¹ • ((S * A - A * S) * g₁),
    ⟨i + (k + j), ?_⟩, aux_eq_lem_12967 (pow_pos p0 i) ?_⟩) (m + 1) m.succ_pos ((Module.End.pow_apply _ _ _).trans (τ.injective.iterate k z).symm)
  · rw [← show g₀ * ω * g₁ * g₀ = _ from congrArg (· * g₀) ((hτ ω).symm.trans this), mul_assoc, e', mul_one]
  · exact ⟨(∏ x : _ × _, (A x.1 x.2).den : ℕ), Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _), 0, by
      rw [pow_zero, one_smul, Nat.cast_smul_eq_nsmul]
      exact aux_mem_lem_2426 fun a b => Finset.dvd_prod_of_mem (fun x : _ × _ => (A x.1 x.2).den) (Finset.mem_univ (a, b))⟩
  · ext a b
    by_contra n
    obtain ⟨l, B, hB⟩ := o (A a b).num.natAbs
    have : (3 ^ (A a b).num.natAbs : ℤ) * (B a b * (A a b).den) = p ^ l * (A a b).num := by
      have := congrFun (congrFun hB a) b
      simp only [RingHom.mapMatrix_apply, map_apply, eq_intCast, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, inv_pow] at this
      qify
      rw [this, ← Rat.mul_den_eq_num]; push_cast; field_simp
    have := Int.natAbs_dvd_natAbs.2 ((Nat.isCoprime_iff_coprime.2 c.symm).pow.dvd_of_dvd_mul_left (Dvd.intro _ this))
    rw [Int.natAbs_pow] at this
    exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Rat.num_ne_zero.2 n)) this).not_gt (Nat.lt_pow_self (by decide))
  · rw [pow_add, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ (p ^ i), Nat.cast_pow, smul_inv_smul₀ (by positivity), pow_add,
      ← smul_mul_smul_comm, smul_sub, ← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem (sub_mem (mul_mem hS o) (mul_mem o hS)) h1
  · rw [smul_add, smul_comm _ 9, ← Nat.cast_smul_eq_nsmul ℚ (p ^ i) (_ • _), Nat.cast_pow, smul_inv_smul₀ (by positivity),
      ← smul_mul_assoc, smul_sub, ← smul_mul_assoc 9, ← mul_smul_comm 9, ← h, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      smul_mul_assoc, ← smul_add]
    refine congrArg _ ((hτ A).trans ?_)
    simp [sub_mul, mul_sub, mul_assoc, e]
theorem aux_sym_369 (b : aux_sym_8415 D₀ D α M Y) (a : D₀.Hom D₀ g₀) (h : g * α = α * g₀) (c : ∀ ω ∈ auxDef_2239 D, ω * g = g * ω) (e : g * g' = 1) :
    D.AuxNs199 D g := by
  have cm : ∀ {A B : aux_sym_5046 D.n ℚ}, (∀ ω ∈ auxDef_2239 D, ω * A = A * ω) → (∀ ω ∈ auxDef_2239 D, ω * B = B * ω) → ∀ ω ∈ auxDef_2239 D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have hm : aux_sym_10576 D.L g := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ g ∘ₗ aux_sym_5248 D.L ℚ)
      (LinearMap.mulRight ℚ g ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ g.mulVecLin)) fun ω w x => by
    change g * ad D.L ℚ _ = ad D.L ℚ (g *ᵥ _) * g
    rw [mulVec_mulVec _ g, ← c ω w, ← mulVec_mulVec, (aux_sym_119 w).ad, (aux_sym_119 w).ad, ← mul_assoc, ← c ω w, mul_assoc, mul_assoc]
    refine congrArg _ (aux_lem_361 b (cm c fun _ w => w _) (cm (fun _ w => w _) c) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h, Matrix.mul_assoc, a.1, Matrix.mul_assoc, h,
      mulVec_mulVec, h, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have aux_sym_3129 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have m := b.2.2.2.1 _ aux_sym_3129
  have I : Is D.L D.L (aux_sym_4062 g) (aux_sym_4062 g') := ⟨by rw [← aux_eq_lem_15563, e, aux_eq_lem_4667], fun x => by
      induction (aux_lem_29828 : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, hm, aux_eq_lem_15563]
      | zero => simp [aux_eq_zero_lem_1359]
      | add x z _ _ a b => rw [mulVec_add, aux_sym_5935, aux_sym_5935, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, aux_sym_8511, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  refine ⟨aux_sym_303.2 (IsUnit.of_mul_eq_one _ e), rfl, hm, fun x o => I.aux_sym_94 (a := aux_sym_816 α D₀.y₀) ?_ (aux_sym_10142 m) ((aux_eq_lem_12938 m).ge o)⟩
  change aux_sym_4062 g *ᵥ aux_sym_4062 α *ᵥ D₀.y₀ ∈ D.X
  rw [mulVec_mulVec, ← aux_eq_lem_15563, h, aux_eq_lem_15563, ← mulVec_mulVec]
  exact b.2.2.2.1 _ (a.2 _ aux_sym_3129)
theorem eq_of_matrix_lem_53 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (x : aux_sym_3583 b ℤ) : aux_sym_7755 (A *ᵥ x) = A.map (Int.cast : ℤ → ℚ) *ᵥ aux_sym_7755 x :=
  funext (RingHom.map_mulVec (Int.castRingHom ℚ) A x)
theorem aux_sym_5846 (d : ∀ i j, (α i j).den ∣ M)
    (sp : ∀ a, (M : ℚ) • aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ α *ᵥ aux_sym_7755 x}) (q : ℚ)
    (c : ∀ ω ∈ auxDef_2239 D, ω * g = g * ω) (h : q • g * α = α * S) (hS : S ∈ aux_sym_10380 _) : M ^ 2 • q • g ∈ aux_sym_10380 _ := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (M : ℚ) • α := by
    choose c hc using d
    exact ⟨.of fun i j => (α i j).num * c i j, Matrix.ext fun i j => by
      rw [Matrix.smul_apply, hc i j]; simp [← Rat.mul_den_eq_num]; ring⟩
  have k : ∀ v ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ α *ᵥ aux_sym_7755 x}, ∃ b, aux_sym_7755 b = (M : ℚ) • (q • g) *ᵥ v :=
    fun v aux_sym_6589 => by
    induction aux_sym_6589 using Submodule.span_induction with
    | mem v aux_sym_6589 =>
      obtain ⟨z, x, w, rfl⟩ := aux_sym_6589
      have hz : ∀ i, z * D.L.c i = D.L.c i * z := fun i => mulVec_injective (funext fun b => by
        simpa [ad, Pi.single_apply, show (D.L.c i).map Int.cast = D.L.c i from rfl] using (w (Pi.single i 1) trivial).2 b trivial)
      have : aux_sym_7836.aux_sym_3395 z ∈ auxDef_2239 D := fun a => by
        simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        exact Finset.sum_congr rfl fun i _ => congrArg _ ((map_mul (aux_sym_7081 _) _ _).symm.trans
          ((congrArg _ (hz i)).trans (map_mul (aux_sym_7081 _) _ _)))
      refine ⟨z *ᵥ A *ᵥ S *ᵥ x, ?_⟩
      rw [eq_of_matrix_lem_53, eq_of_matrix_lem_53, eq_of_matrix_lem_53, hA, smul_mulVec, mulVec_smul, mulVec_mulVec _ (q • g), smul_mul_assoc, ← c _ this,
        ← mul_smul_comm, ← mulVec_mulVec, mulVec_mulVec _ (q • g), h, ← mulVec_mulVec]; rfl
    | zero => exact ⟨0, funext fun _ => by simp [aux_sym_7755]⟩
    | add u v _ _ a b =>
      obtain ⟨⟨a, a1⟩, b, aux_sym_8407⟩ := And.intro a b
      exact ⟨a + b, by rw [mulVec_add, smul_add, ← a1, ← aux_sym_8407]; exact funext fun _ => Int.cast_add _ _⟩
    | smul r v _ a =>
      obtain ⟨a, a1⟩ := a
      exact ⟨r • a, by rw [mulVec_smul, smul_comm, ← a1]; exact funext fun _ => by simp [aux_sym_7755]⟩
  choose b hb using fun j => k _ (sp (Pi.single j 1))
  refine ⟨.of fun i j => b j i, Matrix.ext fun i j => (congrFun (hb j) i).trans ?_⟩
  rw [show aux_sym_7755 (Pi.single j 1) = Pi.single j 1 from funext fun l => by simp [aux_sym_7755, Pi.single_apply]]
  simp [mulVec_smul]; ring
theorem aux_sym_6249 (s : auxDef_194 D₀) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (b : aux_sym_8415 D₀ D α M Y) (d : ∀ i j, (α i j).den ∣ M)
    (sp : ∀ a, (M : ℚ) • aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ α *ᵥ aux_sym_7755 x}) (c : M.Coprime p)
    (a : D₀.AuxNs199 D₀ g₀) (h0 : p ^ j • g₀ ∈ aux_sym_10380 _) (h1 : p ^ j • g₀⁻¹ ∈ aux_sym_10380 _) (hS : S ∈ aux_sym_10380 _) (h : p ^ i • (g₀ - 1) = M ^ 3 • S) :
    ∃ g, D.AuxNs199 D g ∧ α * g₀ = g * α ∧ p ^ j • g ∈ aux_sym_10380 _ ∧ p ^ j • g⁻¹ ∈ aux_sym_10380 _ ∧ ∃ T ∈ aux_sym_10380 _, p ^ i • (g - 1) = M • T := by
  have e := aux_decl_695 a
  have e' := mul_eq_one_comm.1 e
  have Mq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨m, hm⟩ : 9 ∣ M ^ 3 := (show 9 ∣ 3 ^ 3 by decide).trans (pow_dvd_pow_of_dvd aux_sym_7414 3)
  have n := aux_sym_2757 s a.2.2.1 e (c.coprime_dvd_left aux_sym_7414).symm h1 (nsmul_mem hS m) (by rw [h, hm, mul_smul])
  have one : ∀ {i g₀ S}, (∀ ω ∈ auxDef_2239 D₀, ω * g₀ = g₀ * ω) → p ^ j • g₀ ∈ aux_sym_10380 _ → S ∈ aux_sym_10380 _ → p ^ i • (g₀ - 1) = M ^ 3 • S → ∃ g,
      g * α = α * g₀ ∧ (∀ ω ∈ auxDef_2239 D, ω * g = g * ω) ∧ p ^ j • g ∈ aux_sym_10380 _ ∧ ∃ T ∈ aux_sym_10380 _, p ^ i • (g - 1) = M • T :=
    fun {i g₀ S} n h0 hS h => by
    obtain ⟨_, k⟩ := ext s n
    obtain ⟨g, g1, g2, -⟩ := k D α M Y b
    have t1 := aux_sym_5846 d sp (p ^ j : ℕ) g2 (by rw [Matrix.smul_mul, g1, Nat.cast_smul_eq_nsmul, Matrix.mul_smul]) h0
    have t2 := aux_sym_5846 (g := g - 1) d sp (((M ^ 3 : ℕ) : ℚ)⁻¹ * (p ^ i : ℕ)) (fun ω w => by rw [mul_sub, sub_mul, g2 ω w]; simp) (by
      rw [Matrix.smul_mul, Matrix.sub_mul, g1, Matrix.one_mul, ← Matrix.mul_one α, Matrix.mul_assoc, ← Matrix.mul_sub,
        ← Matrix.mul_smul, one_mul, mul_smul, Nat.cast_smul_eq_nsmul, h, ← Nat.cast_smul_eq_nsmul ℚ,
        inv_smul_smul₀ (by positivity), Matrix.mul_one]) hS
    have aux_sym_9222 : p ^ i • (g - 1) = M • M ^ 2 • (((M ^ 3 : ℕ) : ℚ)⁻¹ * (p ^ i : ℕ)) • (g - 1) := by
      simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 1; push_cast; field_simp
    rw [Nat.cast_smul_eq_nsmul] at t1
    obtain ⟨T, u1, aux_sym_8753⟩ := aux_sym_6966.Q.aux_sym_1175 t1 (nsmul_mem (add_mem (nsmul_mem t2 M) (nsmul_mem (one_mem _) (p ^ i))) (p ^ j))
      (c.pow 2 i) (by rw [← aux_sym_9222, ← smul_add, sub_add_cancel, smul_comm, smul_comm (p ^ i)])
    exact ⟨g, g1, g2, aux_eq_lem_12967 (pow_pos M0 2) aux_sym_8753 ▸ u1, _, t2, aux_sym_9222⟩
  obtain ⟨g, g1, g2, aux_sym_8244, aux_sym_10718⟩ := one n h0 hS h
  obtain ⟨g', aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := one (i := j + i) (fun ω w => by
    rw [← one_mul (ω * _), ← e', mul_assoc, ← mul_assoc g₀, ← n ω w, mul_assoc, e, mul_one]) h1 (neg_mem (mul_mem h1 hS)) (by
    rw [smul_neg, ← mul_smul_comm, ← h, smul_mul_smul_comm, ← pow_add, ← smul_neg, mul_sub, e', mul_one, neg_sub])
  have gg : g * g' = 1 := aux_lem_361 b (fun ω w => by rw [← mul_assoc, g2 ω w, mul_assoc, aux_sym_5555 ω w, mul_assoc]) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, aux_sym_5336, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, e, Matrix.mul_one, Matrix.one_mul])
  exact ⟨g, aux_sym_369 b a.2.2 g1 g2 gg, g1.symm, aux_sym_8244, inv_eq_right_inv gg ▸ aux_sym_3657, aux_sym_10718⟩

theorem aux_sym_10691 : primeCoprimeFinsetDef := fun D₀ D n X Γ M A s ⟨_, _, lv, _, _, _, _, Y, _, _, hA⟩ α m => by
  obtain ⟨b, d, -, sp⟩ := hA α m
  refine ⟨fun γ h => ?_, fun p E pp c g₀ h => ?_⟩
  · obtain ⟨S, s1, s2⟩ := aux_lem_29948 (aux_sym_8451 h)
    obtain ⟨g, g1, g2, -, -, T, t1, t2⟩ := aux_sym_6249 (i := 0) (j := 0) s lv.1 lv.2.1 b d sp M.coprime_one_right (aux_lem_10051 h)
      (nsmul_mem (aux_sym_6966.Q.aux_sym_9587 γ) _) (inv_eq_right_inv (aux_sym_6966.Q.aux_eq_lem_11171 γ) ▸ nsmul_mem (aux_sym_6966.Q.aux_sym_9587 γ⁻¹) _) s1
      ((one_smul _ _).trans (sub_eq_of_eq_add' s2))
    obtain ⟨γ', a, rfl⟩ := aux_lem_24660 g1 t1 (eq_add_of_sub_eq' ((one_smul ℕ _).symm.trans t2))
    exact ⟨γ', a, g2⟩
  obtain ⟨j, l, aux_sym_9054⟩ := h.2.1
  obtain ⟨i, S, s1, s2⟩ := aux_sym_6966.Q.aux_iff_lem_1045.1 h.2.2
  obtain ⟨g, g1, g2, aux_sym_8244, aux_sym_10718, t⟩ := aux_sym_6249 s lv.1 lv.2.1 b d sp c (aux_sym_6966.Q.aux_lem_15139 h) (aux_sym_6966.Q.aux_iff_lem_142.1 aux_sym_9054).2.2.1 (aux_sym_6966.Q.aux_iff_lem_142.1 aux_sym_9054).2.2.2 s1 s2
  exact ⟨g, ⟨g1.2.2, ⟨j, l, aux_sym_6966.Q.aux_iff_lem_142.2 ⟨aux_sym_9054.1, (Z.AuxNs34.det_lem_54 g1).ne_zero, aux_sym_8244, aux_sym_10718⟩⟩, aux_sym_6966.Q.aux_iff_lem_1045.2 ⟨i, t⟩⟩, g2⟩

end aux_sym_6671.aux_sym_9728.X
