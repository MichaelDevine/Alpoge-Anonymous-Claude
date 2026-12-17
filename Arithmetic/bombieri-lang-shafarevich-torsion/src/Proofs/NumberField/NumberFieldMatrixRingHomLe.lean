import Proofs.NumberField.NumberFieldPolyMatrixNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix5

namespace AuxNs4304

open Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944 aux_sym_4240 aux_sym_4240.K

variable {L : AuxStruct297} [NumberField L] {e : aux_sym_4014 →+* ℂ} {E : ℚ → aux_sym_4014} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : aux_sym_4014 →+* PadicAlgCl p} {a₀ : aux_sym_9092 (Fin g)}

private theorem aux_le_lem_8525 {α : Type} {f : α → ℝ} (aux_sym_1305 : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => aux_sym_1305 _) fun i _ => by fin_cases i <;> simp [h]

private theorem aux_mem_lem_142 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : aux_sym_9092 n → ℝ} {m : ℝ} {t : aux_sym_9092 n} (aux_sym_1305 : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (aux_sym_9317 : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ MvpolyMatrixNs8.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include aux_sym_1305 even aux_sym_9317 m0

private theorem aux_le_lem_9474 (aux_sym_5201 : ∀ a, ∀ l ∈ AuxStruct291 n, f (a + l) = f a) (nine : ∀ b ∈ MvpolyMatrixNs8.T n 9, f b ≤ m)
    (t₁ : t ∈ MvpolyMatrixNs8.T n 9) (aux_sym_2424 : f (3 • t) = m) (a' : aux_sym_9092 n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ MvpolyMatrixNs8.T n 3 → x ∈ MvpolyMatrixNs8.T n 9 := fun h => MvpolyMatrixNs8.aux_sym_10381 (by decide) h
  classical
  obtain ⟨N, aux_sym_3759, o⟩ := aux_ne_zero_lem_1159 a'
  obtain ⟨a, a₁, a₂⟩ := MvpolyMatrixNs8.aux_lem_165 (mul_ne_zero aux_sym_3759 (by decide : 9 ≠ 0)) aux_sym_5201
  refine (a₂ a' (MvpolyMatrixNs8.aux_sym_10381 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := aux_sym_9317 a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ MvpolyMatrixNs8.T n 9 → x ∈ MvpolyMatrixNs8.T n (N * 9) := fun h => MvpolyMatrixNs8.aux_sym_10381 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (aux_sym_2424 ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, aux_sym_2424] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (aux_le_lem_8525 aux_sym_1305 ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem aux_le_lem_9160 (le : ∀ a, f a ≤ m) (aux_sym_2424 : f (3 • t) = m) (a b : aux_sym_9092 n) (o : f b = m) :
    ∃ β ∈ MvpolyMatrixNs8.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := aux_sym_9317 a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, aux_sym_2424] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (aux_le_lem_8525 aux_sym_1305 ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem aux_le_lem_66 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ MvpolyMatrixNs8.T n 9, ∃ c, c - b ∈ MvpolyMatrixNs8.T n 3 ∧ f c = m) {a x : aux_sym_9092 n}
    {N : ℝ} (aux_sym_4537 : ∀ y, y - a ∈ MvpolyMatrixNs8.T n 9 → f y ≤ N) (hx : x ∈ MvpolyMatrixNs8.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ MvpolyMatrixNs8.T n 3 → x ∈ MvpolyMatrixNs8.T n 9 := fun h => MvpolyMatrixNs8.aux_sym_10381 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ MvpolyMatrixNs8.T n 9, 3 • y = c - x := ⟨_, (MvpolyMatrixNs8.aux_mem_lem_1203 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := aux_sym_9317 (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ MvpolyMatrixNs8.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ MvpolyMatrixNs8.T n 9, f (x - (y - a) + β) ≤ N := fun x h => aux_sym_4537 _
    (aux_mem_lem_142 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (aux_le_lem_8525 aux_sym_1305 ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem aux_le_lem_4281 {j : ℕ} (aux_sym_5201 : ∀ a, ∀ l ∈ AuxStruct291 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ AuxStruct291 n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ MvpolyMatrixNs8.T n 9, f b ≤ m)
    (top : ∀ b ∈ MvpolyMatrixNs8.T n 9, ∃ c, c - b ∈ MvpolyMatrixNs8.T n 3 ∧ f c = m) (a : aux_sym_9092 n) :
    f a ≤ m ∧ ∃ b ∈ MvpolyMatrixNs8.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, aux_sym_2424⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ MvpolyMatrixNs8.T n 9, 3 • t = u :=
    ⟨_, (MvpolyMatrixNs8.aux_mem_lem_1203 three_ne_zero (sub_zero u ▸ u₁ : u ∈ MvpolyMatrixNs8.T n 3) :), by module⟩
  have le := aux_le_lem_9474 aux_sym_1305 even aux_sym_9317 m0 aux_sym_5201 nine t₁ aux_sym_2424
  have step := aux_le_lem_9160 aux_sym_1305 even aux_sym_9317 m0 le aux_sym_2424
  choose B B₁ B₂ using fun a => MvpolyMatrixNs8.aux_lem_165 (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, aux_sym_5201 _ l hl]
  have aux_sym_4537 : ∀ a x, x - a ∈ MvpolyMatrixNs8.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => aux_le_lem_66 aux_sym_1305 even aux_sym_9317 m0 le top (aux_sym_4537 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ AuxStruct291 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => aux_sym_2424 ▸ aux_sym_4537 a _ (sub_mem (nsmul_mem t₁ 3) (MvpolyMatrixNs8.aux_sym_10381 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (aux_sym_1305 _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((aux_sym_1305 _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (aux_sym_4537 a _ ?_)
    exact aux_mem_lem_142 (sub_mem (MvpolyMatrixNs8.aux_sym_10381 (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, aux_sym_3759, o⟩ := aux_ne_zero_lem_1159 a
    obtain ⟨c, c₁, c₂⟩ := MvpolyMatrixNs8.aux_lem_165 aux_sym_3759 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ MvpolyMatrixNs8.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((aux_sym_4537 a _ (aux_mem_lem_142 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (aux_sym_4537 _ _ (aux_mem_lem_142 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (aux_sym_1305 _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem aux_iff_lem_489 {b b' : aux_sym_6119 (Fin g) 9} :
    (∃ t, aux_sym_6445.up b' = aux_sym_6445.up b + 3 • t) ↔ 3 • (aux_sym_9366 b' - aux_sym_9366 b) ∈ AuxStruct291 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [MvpolyMatrixNs4.aux_iff_lem_550, Prod.ext_iff, funext_iff, aux_sym_6445.up, aux_sym_9366, MvpolyMatrixNs4.aux_sym_7502, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem aux_iff_lem_902 (t : p ≠ 3) : (∃ a₀, AuxNs234 ι X.θ a₀) ↔ AuxNs1056 ι fun c => X.θ (aux_sym_9366 c) := by
  have h := of_ring_hom_lem_226 (X.aux_sym_7835.aux_sym_2332 3 (by decide)) ι
  have aux_sym_5201 : ∀ a, ∀ l ∈ AuxStruct291 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.aux_sym_5201 a l hl, norm_mul, MvpolyMatrixNs8.norm_eq_lem_112 h, one_mul]
  have red : ∀ x, 9 • x ∈ AuxStruct291 (Fin g) → ∃ d : aux_sym_6119 (Fin g) 9, x - aux_sym_9366 d ∈ AuxStruct291 (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (aux_sym_9366 d))‖ :=
    fun x o => (MvpolyMatrixNs52.aux_mem_lem_2344 (by decide) o).imp fun d l => ⟨l, by rw [← aux_sym_5201 (aux_sym_9366 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (aux_sym_9366 b)).2
    obtain ⟨d, d₁, d₂⟩ := red (aux_sym_9366 b + β) (smul_add 9 _ β ▸ add_mem (MvpolyMatrixNs52.aux_mem_lem_1292 (by decide) b) (aux_mem_lem_679 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (aux_iff_lem_489 (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : aux_sym_6119 (Fin g) 9 => ‖ι (X.θ (aux_sym_9366 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (aux_sym_9366 c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := of_ring_hom_complex_lem_10 X.aux_sym_5355.sg (r := 3) (by decide) e X.aux_sym_5355.aux_sym_5344 ι
  refine ⟨aux_sym_9366 c, fun z => by simp [z] at m0, aux_le_lem_4281 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 aux_sym_5201
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := MvpolyMatrixNs8.aux_sym_9317 h three_ne_zero (norm_eq_of_prime_lem_11 fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨aux_sym_9366 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ AuxStruct291 _
    convert sub_mem (aux_iff_lem_489.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end AuxNs4304
