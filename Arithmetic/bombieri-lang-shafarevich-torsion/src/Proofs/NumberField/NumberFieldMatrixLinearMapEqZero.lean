import Proofs.NumberField.NumberFieldMatrixSubmoduleEqZero
import Proofs.NumberField.NumberFieldMatrixRingHomLe

namespace AuxNs4304

private theorem aux_eq_zero_lem_950 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ} (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
        neg_zero]

private theorem aux_eq_zero_lem_1785 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q, 3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ) (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine aux_eq_zero_lem_950 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine aux_eq_zero_lem_950 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem aux_eq_lem_2255 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (aux_eq_zero_lem_1785 (div 3 three_ne_zero) k₀ S h j P o)

section Model

open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528

theorem AuxNs1056.of_ring_hom_prime_lem_7 {g p : ℕ} [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p} {e : aux_sym_4014 →+* ℂ} {c c' : ℂ}
    {y y' : aux_sym_6119 (Fin g) 9 → aux_sym_4014} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) (r : AuxNs1056 ι y) :
    AuxNs1056 ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := norm_ne_zero_of_ring_hom_prime_lem_3 ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : AuxStruct297} [NumberField K] [NumberField M] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxStruct92 A} [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p}

omit [NumberField K] in
theorem aux_iff_lem_261 (b : aux_sym_3305 A X π) (t : p ≠ 3)
    (all : (∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ (j : ℕ) (P : AuxStruct92 A), 3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ (N : ℕ) (P : AuxStruct92 A), ¬ p ∣ N → N • P = 0 → γ • P = P) :
    (∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ (N : ℕ) (P : AuxStruct92 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ P : AuxStruct92 A, 3 • P = 0 → γ • P = P) ∧ ∃ a₀, AuxNs234 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (aux_lem_28653 t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ => all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.aux_sym_7594 τ (AuxNs1944.aux_sym_81 b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (AuxNs1944.aux_sym_81 b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.aux_sym_7835.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ne_zero_of_finset_lem_26 γ.1 (S ∪ Finset.univ.image fun i => (β i : aux_sym_4014))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ringHomPrimeNormDef_7 ι 1 (γ ^ k).1 := by simpa only [one_pow] using of_ring_hom_prime_lem_2 f k
  refine aux_eq_lem_2255 (fun n z => (aux_sym_1701.aux_sym_199 K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine aux_eq_lem_9898 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.aux_sym_1139 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.aux_sym_7594 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.aux_decl_496 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

open SchemeGaloisNs AuxNs2092.K

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ}

theorem AuxNs4899.iff_of_exp_lem_2 (F : AuxNs4899 A e g) {Ω} {y : aux_sym_6119 (Fin g) 9 → aux_sym_4014} (k₀ : k ≠ 0)
    (cover : AuxNs769 F.exp.ker Ω k) (rep : AuxNs352 e y (aux_sym_1156 9 Ω)) (aux_sym_1762 : auxDef_10164 A) {w : AuxNs5604 K}
    (t : ¬ aux_sym_4569 w 3) : AuxNs6688 A w ↔ ∀ E : AuxNs79 w, AuxNs1056 E.e y ∧ ∀ s : AuxNs181 K, ringHomPrimeNormDef_7 E.e 1 s.1 →
      ∀ P : AuxStruct92 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, aux_sym_6518, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := aux_sym_1762 e g F
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  let j : V (Fin g) →+ aux_sym_4240.aux_sym_7528.AuxStruct232 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (aux_sym_5201 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    aux_sym_4240.aux_sym_7528.number_field_eq_of_matrix_complex_lem_2 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact aux_sym_2950.T.aux_iff_lem_303.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102 _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := aux_sym_2950.T.aux_iff_lem_303.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, N₀, hj⟩ hε
  have point (c : aux_sym_6119 (Fin g) 9) : aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 c) = aux_sym_283 c := by ext <;> simp [aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366]
  have value (c) : κ * e (y c) = X.c * e (X.θ (aux_sym_1701.aux_sym_9366 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.aux_sym_5355.aux_sym_5344 (aux_sym_1701.aux_sym_9366 c) :)
  have c₀ : X.c ≠ 0 := (aux_sym_9917.aux_ne_zero_lem_413 X.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have aux_sym_3308 (E : AuxNs79 w) (m : ℕ) : aux_sym_4569 w m ↔ E.p ∣ m :=
    (AuxNs372.AuxNs79.aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : AuxNs79 w) : E.p ≠ 3 := fun q => t ((aux_sym_3308 E 3).2 q.dvd)
  have key (E : AuxNs79 w) := aux_iff_lem_261 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.eq_of_ring_hom_prime_lem_8 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (aux_iff_lem_902 (ne E)).2
    ((h E).1.of_ring_hom_prime_lem_7 aux_sym_6518 value)⟩ γ f m R fun d => o ((aux_sym_3308 E m).2 d)⟩
  obtain ⟨three, aux_sym_6859⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((aux_sym_3308 E m).1 d)
  exact ⟨((aux_iff_lem_902 (ne E)).1 aux_sym_6859).of_ring_hom_prime_lem_7 c₀ fun a => (value a).symm, three⟩

end AuxNs4304
