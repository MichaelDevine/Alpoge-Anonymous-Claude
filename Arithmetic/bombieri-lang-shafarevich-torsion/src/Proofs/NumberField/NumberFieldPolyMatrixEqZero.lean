import Proofs.NumberField.NumberFieldPolyMatrixNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff

namespace AuxNs4304

open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528

theorem eq_zero_of_coprime_lem {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem aux_eq_lem_8071 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_1383.finset_sum_eq_lem_93 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := aux_sym_6589 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem ne_zero_of_finset_lem_26 (γ : RingAut aux_sym_4014) (Z : Finset aux_sym_4014) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : aux_sym_4014 => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite aux_sym_4014)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : AuxStruct297} [NumberField K] [NumberField L] [NumberField M] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxStruct92 A} [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p}

omit [NumberField K] in
theorem aux_eq_lem_9898 {γ : AuxNs181 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : AuxStruct92 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : AuxStruct92 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (aux_sym_1701.aux_sym_199 K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem aux_eq_zero_lem_1115 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : aux_sym_3254 (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : AuxNs181 L, aux_sym_10258 ε π φ (AuxNs1944.aux_sym_81 le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : AuxNs181 L,
      ((∀ (j : ℕ) (P : AuxStruct92 A), 2 ^ j • P = 0 → AuxNs1944.aux_sym_81 le γ • P = P) → ∀ j, aux_decl_496 Y.Φ γ (2 ^ j)) ∧
        ∀ a : aux_sym_9092 (Fin n), ∃ a' : aux_sym_9092 (Fin n), Y.Φ γ a = a' ∧ ∀ i, AuxNs1944.aux_sym_81 le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, aux_sym_5355, law⟩ := z.aux_decl_3
  let w : AuxNs181 L →* AddMonoid.End (AuxNs372.AuxStruct92 A) :=
    (DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le)
  let ρ : ι → aux_sym_9092 (Fin n) →+ AuxNs372.AuxStruct92 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N aux_sym_3759
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ aux_sym_1701.AuxStruct291 (Fin n) := z.low
  have up : ∀ a ∈ aux_sym_1701.AuxStruct291 (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_8208 w ρ (aux_sym_1701.AuxStruct291 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, aux_sym_3308⟩ := aux_sym_2950.T.MvpolyMatrixNs24.aux_decl_365 (r := 2) l z.iso.ne
  have fx : ∀ γ : AuxNs181 L, (∀ (j : ℕ) (P : AuxNs372.AuxStruct92 A), 2 ^ j • P = 0 → AuxNs1944.aux_sym_81 le γ • P = P) →
      ∀ j, aux_decl_496 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem_2 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := aux_sym_3308
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have aux_sym_7835 : aux_sym_3574 ε θ Φ := by
    refine of_complex_lem_636 aux_sym_5355 ⟨fun γ N aux_sym_3759 => ?_, fun N aux_sym_3759 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N aux_sym_3759
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : aux_sym_6119 (Fin n) N × ι => aux_sym_4240.aux_sym_4831.finset_eq_lem_59 (ρ x.2 (aux_sym_9366 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := aux_sym_1701.MvpolyMatrixNs52.aux_mem_lem_2344 aux_sym_3759 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AuxNs1944.aux_sym_81 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.aux_sym_8675.aux_sym_4978.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, aux_sym_7835, aux_sym_5355⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem aux_eq_zero_lem_452 (b : aux_sym_3305 A X π) (t : p ≠ 2)
    (h : ∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ (j : ℕ) (P : AuxStruct92 A), 2 ^ j • P = 0 → γ • P = P) {γ : AuxNs181 K}
    (f : ringHomPrimeNormDef_7 ι 1 γ.1) : ∀ (N : ℕ) (P : AuxStruct92 A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := aux_lem_6728 (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have aux_sym_3753 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.aux_sym_5355.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, h_step_46062⟩ := number_field_finrank_le_lem_18 (K := K) (by norm_num) aux_sym_3753
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_step_37264⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxStruct92 A)).comp (AuxNs1944.aux_sym_81 le₁)) fin le_rfl
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  obtain ⟨Y, hY⟩ := aux_eq_zero_lem_1115 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_step_37264 (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : AuxNs79 (AuxNs5077.aux_decl_50 (ι.comp (algebraMap K aux_sym_4014))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := h_step_46062 γ (AuxNs119.aux_eq_lem_4481 E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d))))) f aux_sym_3753)
  have h₂ := (h_step_37264 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : AuxNs181 K₂) (i : ringHomPrimeNormDef_7 ι 1 τ.1) := (hY τ).1 (h (AuxNs1944.aux_sym_81 (le₁.trans le₂) τ) i)
  refine aux_eq_lem_9898 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.aux_sym_1139 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (aux_lem_15885 Y t (by decide) dvd_rfl
    (aux_lem_15298 Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem aux_iff_lem_1325 (b : aux_sym_3305 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_step_43086 : 8 ∣ r) :
    (∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ (N : ℕ) (P : AuxStruct92 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ P : AuxStruct92 A, 4 • P = 0 → γ • P = P) ∧
        aux_sym_4240.K.AuxStruct77 ι fun c : aux_sym_6119 (Fin g) r => X.θ (aux_sym_9366 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), aux_lem_15298 X t r₀ h_step_43086 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => aux_eq_zero_lem_452 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.aux_sym_7594 τ (AuxNs1944.aux_sym_81 b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (AuxNs1944.aux_sym_81 b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.aux_sym_7835.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ne_zero_of_finset_lem_26 γ.1 (S ∪ Finset.univ.image fun i => (β i : aux_sym_4014))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ringHomPrimeNormDef_7 ι 1 (γ ^ k).1 := by simpa only [one_pow] using of_ring_hom_prime_lem_2 f k
  refine aux_eq_lem_8071 (fun n z => (aux_sym_1701.aux_sym_199 K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine aux_eq_lem_9898 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.aux_sym_1139 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.aux_sym_7594 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (aux_lem_15885 X t r₀ h_step_43086 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end AuxNs4304
