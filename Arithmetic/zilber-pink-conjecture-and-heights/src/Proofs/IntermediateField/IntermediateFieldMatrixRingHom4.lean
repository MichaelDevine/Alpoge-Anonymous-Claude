import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.Padic.PadicMatrixZmodIff
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2152
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501)
open aux_sym_2902 (aux_lem_1067 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419)
open aux_sym_2902.aux_sym_6501 (aux_lem_26092)
open aux_sym_4504.K (aux_iff_lem_2089 aux_eq_lem_8832 aux_eq_lem_14076 aux_lem_33225 aux_iff_lem_611 aux_sym_10111 aux_eq_lem_16580)
variable {D : AuxStruct54} {n d M N Q p j : ℕ} {α β β' : aux_sym_5046 D.n ℚ} {γ δ : aux_sym_5527 D.n} {y y' : aux_sym_3583 D.n ℝ} {V : ValuationSubring ℂ} {v : aux_sym_360 p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem of_prime_lem_133 (h : aux_sym_3372 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : aux_sym_3372 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem aux_lem_20271 (k : ∀ p V, P p V) : aux_sym_3372 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem aux_lem_9917 (h : aux_sym_3372 P) (k : aux_sym_3372 Q) : aux_sym_3372 fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem of_complex_lem_823 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, aux_sym_3372 (P i)) : aux_sym_3372 fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem aux_sym_303 (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem aux_lem_40 {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem coprime_lem_5 (h : 0 < d) : aux_sym_3372 fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem aux_mem_lem_463 {c : ℂ} (h : IsAlgebraic ℚ c) : aux_sym_3372 fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine of_prime_lem_133 (coprime_lem_5 (Int.natAbs_pos.2 d0)) fun p V _ l a => aux_lem_40 (aux_sym_303 l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem aux_sym_8451 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_2711 M γ.1 1 := (aux_iff_lem_611.1 h).2
theorem aux_lem_26490 (h : γ ∈ D.aux_sym_5807 N) (c : aux_sym_2711 M γ.1 1) : γ ∈ D.aux_sym_5807 M := aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 h).1, c⟩
theorem aux_lem_15686 {n : ℕ} {A : aux_sym_5046 n ℤ} (c : aux_sym_2711 M A 1) (e : ℕ) : aux_sym_2711 M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact aux_sym_6933
  | succ e a => simpa [pow_succ] using aux_sym_6724 a c
theorem aux_lem_24486 {n : ℕ} (a : M ∈ auxDef_501 n p) (b : N ∈ auxDef_501 n p) : M * N ∈ auxDef_501 n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem aux_lem_21119 {n : ℕ} (a : M ∈ auxDef_501 n p) (j : ℕ) : M ^ j ∈ auxDef_501 n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem aux_mem_lem_972 (n : ℕ) (h : 0 < Q) : aux_sym_3372 fun p _ => Q ∈ auxDef_501 n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem aux_sym_61 {n : ℕ} (hp : p.Prime) (a : M ∈ auxDef_501 n p) {A B : aux_sym_5046 n ℤ} (c : aux_sym_2711 M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ aux_sym_2711 M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (aux_sym_9260 (Dvd.intro_left _ rfl) c)
    have c' := aux_lem_1067.1 (aux_sym_9260 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have aux_sym_7858 : aux_sym_2711 l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := aux_lem_1067.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => aux_lem_15686 (aux_sym_9260 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : aux_sym_5046 n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact aux_lem_15686 aux_sym_7858 e i j)
        (by rw [pow_mul]; exact aux_lem_15686 e2 _ i j)
section
variable {C : D.AuxNs171} {σ : ℂ ≃+* ℂ} {u u' : ℕ → aux_sym_5046 D.n ℤ}
theorem aux_lem_18143 (m : C.AuxNs1714 σ y y' u) (h : γ ∈ D.aux_sym_5807 3) : C.AuxNs1714 σ y (aux_sym_47 γ y') fun N => γ.1 * u N := ((aux_lem_419 D (auxDef_13783 C) σ y y' u m).2.2.1 γ h).1
theorem aux_lt_lem_509 {z : aux_sym_3583 D.n ℝ} (m : C.AuxNs1714 σ y y' u) (m' : C.AuxNs1714 σ y z u') :
    ∃ β ∈ D.aux_sym_5807 3, z = aux_sym_47 β y' ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N) (β.1 * u N) := by
  simpa using (aux_lem_419 D (auxDef_13783 C) σ y y' u m).2.1 1 (one_mem _) z u' ((aux_sym_122.aux_sym_324 y).symm ▸ m')
theorem aux_eq_lem_4433 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.AuxNs1714 σ y y' u) (c : aux_sym_2711 M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (aux_lem_26092 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem aux_exists_lem_387 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_2711 M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (aux_eq_lem_4433 p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using aux_lem_18143 m (aux_sym_10111 d a), by simpa using aux_sym_6724 (aux_sym_8451 a) c⟩
end
theorem aux_sym_9281 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (c2 : F.aux_sym_2246) : AuxNs3633 := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := aux_exists_lem_387 p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => aux_lem_30736 ?_ k⟩
  obtain ⟨β, a, b, e⟩ := aux_lt_lem_509 m m'
  simpa [aux_sym_2962.AuxNs5054.aux_decl_202 c2 a cm.1 b.symm] using e M p

def aux_sym_4569 (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev aux_sym_7115 : aux_sym_5046 n ℚ →+* aux_sym_5046 n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev aux_sym_2648 : aux_sym_5046 n ℤ →+* aux_sym_5046 n ℚ := (Int.castRingHom ℚ).mapMatrix
def aux_sym_9587 : aux_sym_5527 n →* aux_sym_5046 n ℚ := (aux_sym_2648 (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : aux_sym_5046 n ℂ} {x : aux_sym_3583 n ℂ}
theorem aux_lem_28156 (h : a ∈ V) (k : z ∈ aux_sym_4569 V r) : a * z ∈ aux_sym_4569 V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem aux_mem_lem_329 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ aux_sym_4569 V r) (i) : (A *ᵥ x) i ∈ aux_sym_4569 V r :=
  sum_mem (t := .univ) fun j _ => aux_lem_28156 (h i j) (k j)
theorem aux_mem_lem_793 (h : ∀ i k, A i k ∈ aux_sym_4569 V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ aux_sym_4569 V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ aux_lem_28156 (k j) (h i j)
theorem aux_mem_lem_2276 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem aux_mem_lem_1277 (A : aux_sym_5046 n ℤ) (i k) : aux_sym_7115 (aux_sym_2648 A) i k ∈ V := by simp
theorem aux_lem_8613 {A B : aux_sym_5046 n ℤ} (c : aux_sym_2711 N A B) (i k) : (aux_sym_7115 (aux_sym_2648 A) - aux_sym_7115 (aux_sym_2648 B)) i k ∈ aux_sym_4569 V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem aux_lem_16098 {G : Type} [Group G] (f : G →* aux_sym_5046 n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem aux_sym_9275 (α : aux_sym_5046 n ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_135 (aux_sym_8218 (α *ᵥ x)) = aux_sym_7115 α *ᵥ aux_sym_135 (aux_sym_8218 x) := funext fun i => by simp [aux_sym_135, aux_sym_8218, mulVec, dotProduct]
end
def aux_sym_2312 (D : AuxStruct54) (x : aux_sym_3583 D.n ℂ) : Prop := ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0
def complexDef_555 (V : ValuationSubring ℂ) (β : aux_sym_5046 D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → aux_sym_2312 D x → ∀ i, (aux_sym_7115 β *ᵥ x) i ∈ V
variable {x : aux_sym_3583 D.n ℂ}
theorem aux_sym_8342 : aux_sym_10349 v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → aux_sym_2312 D x → ∀ i, (aux_sym_7115 α *ᵥ x - aux_sym_7115 β *ᵥ x) i ∈ aux_sym_4569 v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem aux_iff_lem_614 : aux_sym_10349 v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → aux_sym_2312 D x → ∀ i, (aux_sym_7115 α *ᵥ x - x) i ∈ aux_sym_4569 v.V (p ^ j : ℕ) := by
  simp only [aux_sym_8342, map_one, one_mulVec]
theorem aux_sym_1059 {A B : aux_sym_5046 D.n ℤ} (c : aux_sym_2711 (p ^ j) A B) : aux_sym_10349 v D j (aux_sym_2648 A) (aux_sym_2648 B) :=
  aux_sym_8342.2 fun x a _ => sub_mulVec (aux_sym_7115 (aux_sym_2648 A)) _ x ▸ aux_mem_lem_793 (aux_lem_8613 c) a
theorem aux_lem_10617 (h : L.aux_sym_10576 D.L α) : L.aux_sym_10576 D.L (aux_sym_7115 α) := fun y => by
  have e : ∀ x, aux_sym_7115 (ad D.L ℚ x) = ad D.L ℂ (aux_sym_135 (aux_sym_8218 x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, aux_sym_135, aux_sym_8218]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sum_eq_of_finset_lem_161, L.sum_eq_of_finset_lem_161, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg aux_sym_7115 (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, aux_sym_9275, show aux_sym_135 (aux_sym_8218 (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [aux_sym_135, aux_sym_8218, c]] at this
  rw [mulVec_smul, L.aux_sym_8511, L.aux_sym_8511, mul_smul_comm, smul_mul_assoc, this]
theorem aux_lem_31895 (h : α * β = 1) (x : aux_sym_3583 D.n ℂ) : aux_sym_7115 α *ᵥ aux_sym_7115 β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem aux_lem_13568 (h : aux_sym_10430 D D d α) (c : aux_sym_2312 D x) : aux_sym_2312 D (aux_sym_7115 α *ᵥ x) := fun y u => by
  have t : aux_sym_7115 α⁻¹ *ᵥ aux_sym_135 y = aux_sym_135 (aux_sym_79 α⁻¹ y) := funext fun i => by simp [aux_sym_79, aux_sym_135, mulVec, dotProduct]
  rw [AuxStruct54.aux_sym_905, ← aux_lem_31895 (aux_eq_lem_8832 h) (aux_sym_135 y), ← (aux_lem_10617 h.2.1.1).aux_sym_1028, t]
  exact (congrArg _ (c _ ((aux_lem_33225 h).2.1.2 y u))).trans (mulVec_zero _)
theorem aux_iff_lem_1804 {a : aux_sym_3583 D.n ℚ} : aux_sym_2312 D (aux_sym_135 (aux_sym_8218 a)) ↔ ∀ y ∈ D.X, aux_sym_2902.aux_sym_8701 D y a := forall₂_congr fun y _ => by
  rw [AuxStruct54.aux_sym_905, L.complex_eq_lem_106, ← L.eq_of_matrix_lem_759, aux_sym_2902.aux_sym_8701, funext_iff, funext_iff]; simp [aux_sym_135]
theorem aux_lem_12499 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_10430 D D 1 (aux_sym_9587 γ) := aux_sym_4504.K.aux_lem_11085 h
theorem of_coprime_lem_6 (h : aux_sym_10430 D D d α) (c : d.Coprime p) : complexDef_555 v.V α := fun _ a _ => aux_mem_lem_2276 (fun i k => aux_lem_40 (aux_sym_303 v.lt c) (by
  obtain ⟨A, e⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  have := aux_mem_lem_1277 (V := v.V) A i k
  rw [show aux_sym_2648 A = _ from e] at this
  simpa using this)) a
theorem aux_lem_9826 (p0 : p ≠ 0) (h : aux_sym_10430 D D d β) (k : complexDef_555 v.V β) (k' : complexDef_555 v.V β⁻¹) (a : aux_sym_10430 D D N α) (o : aux_sym_10349 v D j α 1) :
    aux_sym_10349 v D j (β⁻¹ * α * β) 1 := aux_iff_lem_614.2 fun x m c i => by
  choose w hw e using aux_iff_lem_614.1 o _ (k x m c) (aux_lem_13568 h c)
  replace e : aux_sym_7115 α *ᵥ aux_sym_7115 β *ᵥ x - aux_sym_7115 β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • aux_sym_7115 β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, aux_lem_13568 a (aux_lem_13568 h c) y u, aux_lem_13568 h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, aux_lem_31895 (aux_eq_lem_14076 h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def subgroupDef_39 (v : aux_sym_360 p) (D : AuxStruct54) (M j : ℕ) : Subgroup (aux_sym_5527 D.n) where
  carrier := aux_sym_326 v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, aux_iff_lem_614.2 fun x m c i => by
    have := add_mem (aux_mem_lem_329 (aux_mem_lem_1277 γ.1) (aux_iff_lem_614.1 b.2 x m c) i) (aux_iff_lem_614.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (aux_sym_7115 t *ᵥ x - x) i) (aux_sym_9587.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one aux_sym_2648) ▸ aux_sym_1059 aux_sym_6933⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, aux_iff_lem_614.2 fun x m c i => by
    have := neg_mem (aux_mem_lem_329 (aux_mem_lem_1277 γ⁻¹.1) (aux_iff_lem_614.1 a.2 x m c) i)
    rwa [mulVec_sub, aux_lem_31895 (α := aux_sym_2648 γ⁻¹.1) (β := aux_sym_3395 γ.1) (L.aux_eq_lem_10532 γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem aux_lem_22754 (h : γ ∈ D.aux_sym_5807 (M * p ^ j)) : γ ∈ aux_sym_326 v D M j :=
  ⟨aux_sym_10111 (Dvd.intro _ rfl) h, (map_one aux_sym_2648) ▸ aux_sym_1059 (aux_sym_9260 (Dvd.intro_left _ rfl) (aux_sym_8451 h))⟩
theorem eq_of_coprime_lem_11 (p0 : p ≠ 0) (h : aux_sym_10430 D D d α) (c : d.Coprime p) (u : δ ∈ aux_sym_326 v D (M * d ^ 2) j) :
    ∃ γ ∈ aux_sym_326 v D M j, α⁻¹ * aux_sym_9587 δ * α = aux_sym_9587 γ :=
  let ⟨γ, a, e⟩ := aux_eq_lem_16580 h u.1
  ⟨γ, ⟨a, (show aux_sym_3395 γ.1 = α⁻¹ * aux_sym_9587 δ * α from e) ▸ aux_lem_9826 p0 h (of_coprime_lem_6 h c) (of_coprime_lem_6 (aux_lem_33225 h) c) (aux_lem_12499 u.1) u.2⟩, e.symm⟩

variable {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {C : D.AuxNs171} {g : T.G} {A : Subgroup T.G} {f : T.R}
def aux_decl_11 (o : AuxNs895 T D) (S : Subgroup (aux_sym_5527 D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = aux_sym_9587 γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [aux_lem_16098, aux_lem_16098, b]⟩
theorem aux_sym_9676 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_9587 γ := by
  rw [is.aux_sym_5807 g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem aux_injective_lem_90 : Function.Injective (aux_sym_9587 : aux_sym_5527 n → _) := fun _ _ e => Units.ext (aux_sym_4504.K.aux_lem_3805 e)
theorem aux_eq_lem_7718 (o : AuxNs895 T D) (h : γ ∈ D.aux_sym_5807 M) : ∃ g, o.mat g = aux_sym_9587 γ := (o.inj.2 _).2 ⟨1, aux_lem_12499 h⟩
theorem aux_sym_5324 (l : auxDef_11428 v o M j A) (e : o.mat g = aux_sym_9587 γ) : g ∈ A ↔ γ ∈ aux_sym_326 v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => aux_injective_lem_90 (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem aux_eq_lem_2915 (e : o.mat g = aux_sym_9587 γ) (x : T.X) : o.pr (g • x) = aux_sym_47 γ (o.pr x) := by rw [o.eqv, e]; exact aux_sym_4504.K.aux_eq_lem_2869 γ _
theorem aux_sym_961 (m : T.aux_sym_6412) (i : m.κ) : m.z i ∈ T.aux_sym_35 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem aux_eq_lem_12397 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem aux_decl_321 (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.aux_sym_35 A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.aux_sym_2867 g f x)
end aux_sym_6671.aux_sym_3000.aux_sym_2152
