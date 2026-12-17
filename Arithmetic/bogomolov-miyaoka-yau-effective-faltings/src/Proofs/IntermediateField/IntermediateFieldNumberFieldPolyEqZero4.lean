import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq41
import Proofs.NumberField.NumberFieldPolyMatrix14
import Proofs.Submodule.TraceSubmoduleLinearMapEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq8

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module

theorem eq_zero_of_coprime_lem {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G}
    (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem aux_eq_lem_8071 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, aux_sym_6589⟩ := AuxNs4048.finset_sum_eq_lem_146 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := aux_sym_6589 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
      neg_zero]

theorem ne_zero_of_finset_lem_26 (γ : RingAut auxDef_6726) (Z : Finset auxDef_6726) :
    ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : auxDef_6726 => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i,
        (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite auxDef_6726)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : intermediateFieldDef_80} [NumberField K] [NumberField L] [NumberField M] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ} {ε : ℚ → auxDef_6726}
  {g p : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}
    [Fact p.Prime] {ι : auxDef_6726 →+* PadicAlgCl p}

omit [NumberField K] in
theorem aux_eq_lem_9898 {γ : auxDef_8156 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : auxDef_4766 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ)
      (P : auxDef_4766 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P :=
    (aux_lem_20477 K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem aux_eq_zero_lem_1115 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : AuxNs4048.AuxNs6550
    (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : auxDef_8156 L, AuxNs4048.linearMapDef_119 ε π φ (aux_decl_105 le γ)) :
      ∃ Y : MatrixRingHomComplexStruct2 L e ε (Fin n), ∀ γ : auxDef_8156 L,
      ((∀ (j : ℕ) (P : auxDef_4766 A), 2 ^ j • P = 0 → aux_decl_105 le γ • P = P) → ∀ j,
        auxDef_13098 Y.Φ γ (2 ^ j)) ∧
        ∀ a : auxDef_12653 (Fin n), ∃ a' : auxDef_12653 (Fin n), Y.Φ γ a = a' ∧ ∀ i,
          aux_decl_105 le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, aux_sym_5355, law⟩ := z.aux_ne_zero_lem_549
  let w : auxDef_8156 L →* AddMonoid.End (auxDef_4766 A) :=
    (DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 A)).comp (aux_decl_105 le)
  let ρ : ι → auxDef_12653 (Fin n) →+ auxDef_4766 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := aux_ne_zero_lem_182 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N aux_sym_3759
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ auxDef_6338 (Fin n) := z.low
  have up : ∀ a ∈ auxDef_6338 (Fin n), ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ :=
    AuxNs4048.aux_eq_lem_9824 w ρ (auxDef_6338 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, aux_sym_3308⟩ := coprime_exists_lem (r := 2) l z.iso.ne
  have fx : ∀ γ : auxDef_8156 L, (∀ (j : ℕ) (P : auxDef_4766 A), 2 ^ j • P = 0 →
    aux_decl_105 le γ • P = P) →
      ∀ j, auxDef_13098 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (AuxNs4048.eq_zero_of_coprime_lem_3 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := aux_sym_3308
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have aux_sym_7835 : LinearMapRingHomComplexStruct ε θ Φ := by
    refine of_complex_lem_744 aux_sym_5355 ⟨fun γ N aux_sym_3759 => ?_, fun N aux_sym_3759 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N aux_sym_3759
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : auxDef_246 (Fin n) N × ι =>
        finset_eq_lem_153 (ρ x.2 (auxDef_8180 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := aux_mem_lem_1571 aux_sym_3759 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (aux_decl_105 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.aux_sym_8675.eq_zero_of_number_field_lem_12.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, aux_sym_7835, aux_sym_5355⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem aux_eq_zero_lem_452 (b : AuxNs4048.AuxNs872 A X π) (t : p ≠ 2)
    (h : ∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ (j : ℕ) (P : auxDef_4766 A),
      2 ^ j • P = 0 → γ • P = P) {γ : auxDef_8156 K}
    (f : ringHomPrimeNormDef_2 ι 1 γ.1) : ∀ (N : ℕ) (P : auxDef_4766 A), ¬ p ∣ N → N • P = 0 →
      γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ :=
    AuxNs4048.matrix_linear_map_iff_lem (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have aux_sym_3753 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.aux_sym_5355.ex, map_one, complexExpDef_7, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, h_step_46062⟩ := AuxNs5712.number_field_finrank_le_lem_18 (K := K) (by norm_num) aux_sym_3753
  have fin := aux_lem_23560 aux_lem_20477 A (by
    norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_step_37264⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 A)).comp (aux_decl_105 le₁))
      fin le_rfl
    ((finset_eq_lem_53 fin).imp fun S k γ => k (aux_decl_105 le₁ γ))
  obtain ⟨Y, hY⟩ := aux_eq_zero_lem_1115 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_step_37264 (aux_decl_105 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : AuxNs6421 (aux_sym_9762.idealAlgHomNormDef_2 (ι.comp (algebraMap K auxDef_6726))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := h_step_46062 γ (aux_eq_lem_976 E (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_1166 _).1 d))))) f
      aux_sym_3753)
  have h₂ := (h_step_37264 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : auxDef_8156 K₂) (i : ringHomPrimeNormDef_2 ι 1 τ.1) :=
    (hY τ).1 (h (aux_decl_105 (le₁.trans le₂) τ) i)
  refine aux_eq_lem_9898 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ :=
    b.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c =>
    n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.aux_sym_1139 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (aux_lem_15885 Y t (by
    decide) dvd_rfl
    (aux_lem_15298 Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem aux_iff_lem_1325 (b : AuxNs4048.AuxNs872 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0)
    (h_step_43086 : 8 ∣ r) :
    (∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ (N : ℕ) (P : auxDef_4766 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ P : auxDef_4766 A, 4 • P = 0 →
        γ • P = P) ∧
        AuxNs3220.ringHomPrimeNormDef ι fun c : auxDef_246 (Fin g) r => X.θ (auxDef_8180 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j :=
    fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2),
    aux_lem_15298 X t r₀ h_step_43086 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => aux_eq_zero_lem_452 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.aux_sym_7594 τ (aux_decl_105 b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (aux_decl_105 b.le τ) f
        (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.aux_sym_7835.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ne_zero_of_finset_lem_26 γ.1 (S ∪ Finset.univ.image fun i => (β i : auxDef_6726))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ringHomPrimeNormDef_2 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using AuxNs3220.of_ring_hom_prime_lem_3 f k
  refine aux_eq_lem_8071 (fun n z => (aux_lem_20477 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine aux_eq_lem_9898 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.aux_sym_1139 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.aux_sym_7594 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (aux_lem_15885 X t r₀ h_step_43086 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by
      simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

theorem norm_ne_zero_of_ring_hom_prime_lem_3 {I : Type} {p : ℕ} [Fact p.Prime] (ι : auxDef_6726 →+* PadicAlgCl p)
    {e : auxDef_6726 →+* ℂ} {c c' : ℂ}
    {y y' : I → auxDef_6726} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem ring_hom_prime_iff_lem_2 {n g : ℕ} {y : auxDef_246 (Fin g) 8 → auxDef_6726} :
    auxDef_9686 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : auxDef_6726 →+* PadicAlgCl p), n < p → ∀ b : auxDef_246 (Fin g) 8, ∃ b',
      (∃ l, 4 • (auxDef_9866 b' - auxDef_9866 b) = aux_sym_1429 l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have aux_sym_3679 (b b' : auxDef_246 (Fin g) 8) (t) :
    auxDef_12637 b' = auxDef_12637 b + 2 • t ↔
    4 • (auxDef_9866 b' - auxDef_9866 b) = aux_sym_1429 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (aux_sym_3679 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (aux_sym_3679 b c t).2 q⟩, rfl⟩, z, le a⟩

theorem aux_lem_24394 : numberFieldRingHomComplexDef_6 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, aux_sym_6518, hy⟩
  rw [ring_hom_prime_iff_lem_2]
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  let j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26 (AuxNs4048.auxDef_3296 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixComplexDef_131 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    AuxNs4048.number_field_eq_of_matrix_complex_lem (A := AuxNs4048.auxDef_3296 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact aux_iff_lem_1042.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (AuxNs4048.complex_eq_of_matrix_lem_21 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := aux_iff_lem_1042.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (AuxNs4048.complex_eq_of_matrix_lem_21 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, N₀, hj⟩ hε
  have point (c : auxDef_246 (Fin g) 8) :
    aux_sym_10426 (auxDef_8180 c) = auxDef_9866 c := by
      ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180]
  have value (c) : κ * e (y c) = X.c * e (X.θ (auxDef_8180 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.aux_sym_5355.aux_sym_5344 (auxDef_8180 c) :)
  have c₀ : X.c ≠ 0 := (aux_ne_zero_lem_279 X.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have aux_sym_3679 (c c' : auxDef_246 (Fin g) 8) :
    4 • (auxDef_8180 c' - auxDef_8180 c) ∈ auxDef_6338 _ ↔ ∃ l,
    4 • (auxDef_9866 c' - auxDef_9866 c) = aux_sym_1429 l := by
    rw [aux_iff_lem_353,
      show aux_sym_10426 (4 • (auxDef_8180 c' - auxDef_8180 c)) = 4 • (auxDef_9866
      c' - auxDef_9866 c) by
        ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : auxDef_6726 →+* PadicAlgCl p) (lt : n < p) :=
      (aux_iff_lem_1325 (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : AuxNs6421 (aux_sym_9762.idealAlgHomNormDef_2 (ι.comp (algebraMap K auxDef_6726))) :=
          ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d =>
          o (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_1166 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q =>
      ⟨(aux_sym_3679 c c').1 q.1, norm_ne_zero_of_ring_hom_prime_lem_3 ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : AuxNs6421 w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p :=
    (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.aux_iff_lem_1166 _).1 ((AuxNs6421.aux_iff_lem_1166 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (aux_iff_lem_1325 (ι := E'.e) b (by omega) (by
    decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q =>
      ⟨(aux_sym_3679 c c').2 q.1, norm_ne_zero_of_ring_hom_prime_lem_3 _ aux_sym_6518 value q.2⟩⟩ γ f m R
      fun d => o ((D.aux_iff_lem_1166 _).2 (Int.natCast_dvd_natCast.2 d))

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}

theorem aux_sym_280.aux_eq_lem_11801 {l : auxDef_5114 (Fin g)} (hl : X.map l = 0)
    (t : auxDef_5114 (Fin g)) :
    aux_decl_655 1 (16 • l) (aux_decl_655 1 t (matrixComplexDef_110 X.Ω)) = complexExpDef_7
      (2 * auxDef_850 ((16 : ℝ) • t) l) • aux_decl_655 1 t (matrixComplexDef_110 X.Ω) := by
  conv_rhs => rw [← (aux_sym_280.aux_lem_8813 (X := X)).2 l hl]
  rw [eq_of_complex_lem_118, eq_of_complex_lem_118, add_comm,
    aux_eq_lem_15463 _ t, aux_eq_lem_9137, aux_eq_lem_8181, smul_smul,
    ← eq_of_complex_lem_1045]
  congr 2
  push_cast
  ring

theorem aux_lem_12097 : submoduleComplexDef_5 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (auxDef_246 (Fin g) (16 * k))) :
    ∀ c : _ → ℂ, F = ∑ b, c b • aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 b)) →
        F ∈ Submodule.span ℂ (Set.range X.aux_decl_183) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ :
        ∃ l, X.map l = 0 ∧
        1 - complexExpDef_7 (2 * auxDef_850 ((16 : ℝ) • auxDef_9866 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl =>
          (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (auxDef_850 ((16 : ℝ) • auxDef_9866 a) l : ℂ) = _ * (n : ℂ) by
            linear_combination hn)
      refine ih (fun b => (1 - complexExpDef_7 (2 * auxDef_850 ((16 : ℝ) • auxDef_9866 a) l))⁻¹ *
        (c b *
        (complexExpDef_7 (2 * auxDef_850 ((16 : ℝ) • auxDef_9866 b) l) - complexExpDef_7
          (2 * auxDef_850 ((16 : ℝ) • auxDef_9866 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, sum_eq_of_complex_finset_lem_13]
        simp only [eq_of_complex_lem_14, aux_sym_280.aux_eq_lem_11801 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (complexExpDef_7 (2 * auxDef_850 ((16 : ℝ) • auxDef_9866 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.aux_sym_5808.complex_sum_eq_lem_35 (m := 16 * k) ⟨8 * k, by
    ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.aux_lem_157.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField IntermediateField

variable {L : intermediateFieldDef_13} [NumberField L] {p n : ℕ}

private theorem number_field_norm_le_of_ring_hom_lem [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L)
    (ι : aux_sym_7787 →+* PadicAlgCl p) {γ : RingAut aux_sym_7787}
    {z : aux_sym_7787} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ :=
    aux_sym_9762.norm_le_of_ring_hom_lem_3 (aux_sym_9762.aux_lem_26194 h)
    (ι.comp ((γ : aux_sym_7787 →+* aux_sym_7787).comp (algebraMap L aux_sym_7787)))
    (ι.comp (algebraMap L aux_sym_7787)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) aux_sym_7787
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (aux_sym_9762.norm_le_of_number_field_lem_2
    ((ι.comp ((γ : aux_sym_7787 →+* aux_sym_7787).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem aux_lem_26626 : numberFieldPrimeDef := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : intermediateFieldDef_13) := {}
    refine of_prime_lem_98 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz =>
      h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((AuxNs6421.aux_iff_lem_1166 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ aux_sym_7787), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := number_field_norm_le_of_ring_hom_lem (h p hp.out hn) ι hz ne
  exact hi.not_gt (by
    simpa using f _ (aux_sym_9762.norm_le_lem_302 (ι.comp (algebraMap L aux_sym_7787)) _))

end AuxNs4304

end
