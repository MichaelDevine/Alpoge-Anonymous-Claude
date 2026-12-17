import Proofs.Valuation.ValuationDerivationPoly4
import Proofs.Norm.NormMod4

noncomputable section
namespace aux_sym_5167.AuxNs1900
open aux_sym_5167.AuxNs3564

structure AuxStruct114 (κ : Type) [Field κ] where
  D : Type
  v : D → Valuation κ Γ
  C : Subfield κ
  two : (2 : κ) = 0
  const : ∀ d, ∀ c ∈ C, v d c ≤ 1
  reg : ∀ x, (∀ d, v d x ≤ 1) → x ∈ C
  aux_sym_1508 : κ → κ
  aux_sym_5220 : ∀ x y, aux_sym_1508 (x + y) = aux_sym_1508 x + aux_sym_1508 y
  fld_2901 : ∀ x y, aux_sym_1508 (x ^ 2 * y) = x ^ 2 * aux_sym_1508 y
  aux_sym_4909 : aux_sym_1508 1 = 0
  ker : ∀ x, aux_sym_1508 x = 0 → ∃ y, x = y ^ 2
  aux_sym_10098 : ∀ d x, v d x ≤ 1 → v d (aux_sym_1508 x) ≤ 1

namespace AuxStruct114
variable {κ : Type} [Field κ] (G : AuxStruct114 κ) (t : κ)
def H (k : ℕ) (x : κ) : Prop := ∀ d, G.v d x ≤ max 1 (G.v d t) ^ k
def Top (n : ℕ) (p : κ) : Prop := ∀ d, 1 < G.v d t → G.v d p = G.v d t ^ n
variable {G t} {x y p c : κ} {j k n : ℕ}
theorem H.aux_sym_135 (h : c ∈ G.C) : G.H t 0 c := fun d => by simpa using G.const d c h
theorem H.aux_sym_62 : G.H t 0 1 := H.aux_sym_135 G.C.one_mem
theorem H.aux_decl_268 : G.H t 1 t := fun _ => by simp
theorem H.mono (a : G.H t j x) (e : j ≤ k) : G.H t k x :=
  fun d => (a d).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem H.mul (a : G.H t j x) (b : G.H t k y) : G.H t (j + k) (x * y) :=
  fun d => by rw [map_mul, pow_add]; exact mul_le_mul' (a d) (b d)
theorem H.pow (a : G.H t j x) (n : ℕ) : G.H t (j * n) (x ^ n) :=
  fun d => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a d) n
theorem H.add (a : G.H t j x) (b : G.H t k y) : G.H t (max j k) (x + y) :=
  fun d => (G.v d).map_add_le (a.mono (le_max_left _ _) d) (b.mono (le_max_right _ _) d)
theorem H.toC (a : G.H t 0 x) : x ∈ G.C := G.reg x fun d => by simpa using a d
theorem H.aux_sym_196 (a : G.H t (j * 2) (x ^ 2)) : G.H t j x := fun d => by
  have := a d
  rw [map_pow, pow_mul] at this
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero).1 this
theorem H.aux_sym_363 (a : G.H (t ^ 2) j x) : G.H t (2 * j) x := fun d => by
  refine (a d).trans ?_
  rw [pow_mul, map_pow]
  exact pow_le_pow_left' (max_le (one_le_pow_of_one_le' (le_max_left _ _) 2) (pow_le_pow_left' (le_max_right _ _) 2)) j
theorem aux_sym_303 (h : c ∈ G.C) (h0 : c ≠ 0) (d : G.D) : G.v d c = 1 := by
  refine le_antisymm (G.const d c h) ?_
  have := G.const d _ (G.C.inv_mem h)
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 h0))] at this
theorem aux_sym_1867 (n : ℕ) : G.Top t n (t ^ n) := fun d _ => map_pow _ _ _
theorem aux_lem_18749 (n : ℕ) : G.Top t n ((1 + t) ^ n) := fun d h => by
  rw [map_pow, (G.v d).map_add_eq_of_lt_right (by simpa using h)]
theorem aux_lem_114 (hp : G.Top t n p) (hx : G.H t k x) (hy : G.H t (n + j) y) (e : y = p * x) : G.H t j x := fun d => by
  rcases le_or_gt (G.v d t) 1 with a | a
  · simpa [max_eq_left a] using hx d
  · have := hy d
    rw [e, map_mul, hp d a, max_eq_right a.le, pow_add] at this
    rw [max_eq_right a.le]
    exact le_of_mul_le_mul_left this (pow_pos (zero_lt_one.trans a) n)
variable (ht : t ∉ G.C)
include ht
theorem aux_lem_4187 : t ≠ 0 := fun e => ht (e ▸ G.C.zero_mem)
theorem aux_ne_zero_lem_863 : 1 + t ≠ 0 := fun e => ht (by
  rw [show t = -1 by linear_combination e]; exact G.C.neg_mem G.C.one_mem)
theorem aux_sym_256 (hp : G.Top t n p) (hx : G.H t k x) (hy : G.H t j y) (e : y = p * x) (hj : j < n) : x = 0 := by
  by_contra h0
  have hc := (aux_lem_114 (j := 0) hp hx (hy.mono hj.le) e).toC
  refine ht (G.reg t fun d => le_of_not_gt fun a => ?_)
  have := hy d
  rw [e, map_mul, hp d a, max_eq_right a.le, aux_sym_303 hc h0, mul_one] at this
  exact (pow_lt_pow_right₀ a hj).not_ge this
theorem zero' (hc : c ∈ G.C) (hx : G.H t k x) (e : c = t * x) : c = 0 ∧ x = 0 := by
  have := aux_sym_256 ht (aux_sym_1867 1) hx (H.aux_sym_135 hc) (by simpa using e) one_pos
  exact ⟨by rw [e, this, mul_zero], this⟩
omit ht in
theorem H.aux_sym_1508 (a : G.H t (j * 2) x) : G.H t (j * 2) (G.aux_sym_1508 x) := fun d => by
  rcases le_or_gt (G.v d t) 1 with b | b
  · simpa [max_eq_left b] using G.aux_sym_10098 d x (by simpa [max_eq_left b] using a d)
  · have h0 : 0 < G.v d t ^ (j * 2) := pow_pos (zero_lt_one.trans b) _
    have e : ∀ z, G.v d ((t ^ j)⁻¹ ^ 2 * z) ≤ 1 ↔ G.v d z ≤ max 1 (G.v d t) ^ (j * 2) := fun z => by
      rw [inv_pow, ← pow_mul, map_mul, map_inv₀, map_pow, inv_mul_le_iff₀ h0, mul_one, max_eq_right b.le]
    rw [← e, ← G.fld_2901]; exact G.aux_sym_10098 d _ ((e x).2 (a d))

macro "hh" : tactic => `(tactic| ((with_reducible apply AuxStruct114.H.mono); (focus (repeat' with_reducible first | assumption | exact AuxStruct114.H.aux_decl_268 | exact AuxStruct114.H.aux_sym_135 (by assumption) | exact AuxStruct114.H.aux_sym_62 | apply AuxStruct114.H.add | apply AuxStruct114.H.mul | apply AuxStruct114.H.pow)); decide))

omit ht in
theorem aux_sym_58 (G : AuxStruct114 κ) (e : x ^ 2 = y ^ 2) : x = y := by
  have : (x - y) ^ 2 = 0 := by linear_combination e + (y ^ 2 - x * y) * G.two
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem split {g : κ} (hx : G.H t 2 x) (hy : G.H t 2 y) (e : g ^ 2 = t ^ 6 * x + y) :
    ∃ a b, G.H t 1 a ∧ G.H t 1 b ∧ x = a ^ 2 ∧ y = b ^ 2 ∧ g = t ^ 3 * a + b := by
  have e1 : G.aux_sym_1508 y = t ^ 6 * G.aux_sym_1508 x := by
    have := G.fld_2901 g 1
    rw [mul_one, G.aux_sym_4909, mul_zero, e, G.aux_sym_5220, show t ^ 6 = (t ^ 3) ^ 2 by ring, G.fld_2901] at this
    linear_combination this - t ^ 6 * G.aux_sym_1508 x * G.two
  have e2 := aux_sym_256 ht (aux_sym_1867 6) (H.aux_sym_1508 (j := 1) hx) (H.aux_sym_1508 (j := 1) hy) e1 (by decide)
  obtain ⟨a, rfl⟩ := G.ker x e2
  obtain ⟨b, rfl⟩ := G.ker y (by rw [e1, e2, mul_zero])
  exact ⟨a, b, H.aux_sym_196 hx, H.aux_sym_196 hy, rfl, rfl, G.aux_sym_58 (by linear_combination e - t ^ 3 * a * b * G.two)⟩
theorem low {g y' : κ} (hg : G.H t 8 g) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : g * t = t ^ 7 * y + y') :
    G.H t 2 y ∧ G.H t 2 (g + t ^ 6 * y) ∧ y' = t * (g + t ^ 6 * y) := by
  have e1 : y' = t ^ 1 * (g + t ^ 6 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have h1 : G.H t 2 (g + t ^ 6 * y) := aux_lem_114 (k := 9) (aux_sym_1867 1) (by hh) hy' e1
  exact ⟨aux_lem_114 (y := g + (g + t ^ 6 * y)) (aux_sym_1867 6) hy (by hh) (by linear_combination g * G.two), h1, by simpa using e1⟩
theorem aux_sym_1247 {g y' : κ} (hg : G.H t 2 g) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : g ^ 4 * t = t ^ 7 * y + y') :
    ∃ a b, G.H t 1 a ∧ G.H t 1 b ∧ y = a ^ 2 ∧ y' = t * b ^ 2 ∧ g ^ 2 = t ^ 3 * a + b := by
  obtain ⟨h1, h2, h3⟩ := low ht (hg.pow 4) hy hy' e
  obtain ⟨a, b, ha, hb, e1, e2, aux_sym_7858⟩ := split (g := g ^ 2) ht h1 h2 (by linear_combination -t ^ 6 * y * G.two)
  exact ⟨a, b, ha, hb, e1, by rw [h3, e2], aux_sym_7858⟩
theorem aux_sym_2187 {y' : κ} (hx : G.H t 2 x) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 4 * x = t ^ 7 * y + y') : x = 0 := by
  have e1 : x + t ^ 3 * y = 0 := aux_sym_256 (k := 6) ht (aux_sym_1867 4) (by hh) hy'
    (by linear_combination -e - t ^ 7 * y * G.two) (by decide)
  have e2 := aux_sym_256 ht (aux_sym_1867 3) hy hx (by linear_combination e1 - t ^ 3 * y * G.two) (by decide)
  simpa [e2] using e1
theorem aux_decl_269 {y' n : κ} (hn : n ∈ G.C) (hx : G.H t 4 x) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (e : (1 + t) ^ 4 * x * (t + n * (1 + t) ^ 2) = t ^ 7 * y + y') : ∃ k ∈ G.C, ∃ k' ∈ G.C,
      x = k * t * (t + n * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + n ^ 2 * t ^ 2) + k' * t * (t + n * (1 + t) ^ 2) := by
  have two := G.two
  obtain ⟨N, hN⟩ : ∃ N, N = t + n * (1 + t) ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (1 + t) ^ 4 := ⟨_, rfl⟩
  have aux_sym_7757 : G.H t 2 N := by rw [hN]; hh
  have aux_sym_8722 : G.H t 4 L := by rw [hL]; hh
  have h_step_53533 : G.Top t 4 L := hL ▸ aux_lem_18749 4
  have aux_sym_755 : L = 1 + t ^ 4 := by rw [hL]; linear_combination (2 * t + 3 * t ^ 2 + 2 * t ^ 3) * two
  have aux_sym_6595 : N ^ 2 = t ^ 2 + n ^ 2 * L := by rw [hN, hL]; linear_combination t * n * (1 + t) ^ 2 * two
  rw [← hN, ← hL] at e ⊢
  have hk : x * N * t + L * y ∈ G.C := (aux_lem_114 (k := 7) (j := 0) (y := y + t * y') h_step_53533 (by hh) (by hh)
    (by c2 two, t * e + (L + 1 + t ^ 4) * y * aux_sym_755)).toC
  obtain ⟨k, aux_sym_6527⟩ : ∃ k, k = x * N * t + L * y := ⟨_, rfl⟩
  rw [← aux_sym_6527] at hk
  have aux_sym_8197 : x + k * t * N = L * ((1 + n ^ 2 * t ^ 2) * x + y * t * N) := by
    c2 two, t * N * aux_sym_6527 + x * t ^ 2 * aux_sym_6595 + x * aux_sym_755
  have hk' := (aux_lem_114 (k := 6) (j := 0) h_step_53533 (by hh) (by hh) aux_sym_8197).toC
  obtain ⟨k', h_step_46351⟩ : ∃ k', k' = (1 + n ^ 2 * t ^ 2) * x + y * t * N := ⟨_, rfl⟩
  rw [← h_step_46351] at hk' aux_sym_8197
  refine ⟨k, hk, k', hk', by linear_combination aux_sym_8197 - k * t * N * two, ?_⟩
  apply mul_left_cancel₀ (hL ▸ pow_ne_zero 4 (aux_ne_zero_lem_863 ht) : L ≠ 0)
  c2 two, aux_sym_6527 + t * N * aux_sym_8197 + k * t ^ 2 * aux_sym_6595 + k * aux_sym_755
theorem aux_sym_294 {a b : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C) (e : a + b * t + c * t ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 1) (x := b + c * t) ht ha (by hh) (by linear_combination e - (b * t + c * t ^ 2) * G.two)
  exact ⟨h1, zero' ht hb (H.aux_sym_135 hc) (by linear_combination h2 - c * t * G.two)⟩
theorem aux_sym_378 {a b i₀ i₁ i₂ : κ} (ha : G.H t 1 a) (hb : G.H t 1 b) (h0 : i₀ ∈ G.C) (h1 : i₁ ∈ G.C) (h2 : i₂ ∈ G.C)
    (e : a + t * b + i₀ + i₁ * t + i₂ * t ^ 2 = 0) : ∃ c ∈ G.C, a = i₀ + c * t ∧ b = c + i₁ + i₂ * t := by
  have e1 : a + i₀ = t ^ 1 * (b + i₁ + i₂ * t) := by linear_combination e - t * (b + i₁ + i₂ * t) * G.two
  refine ⟨_, (aux_lem_114 (k := 1) (j := 0) (aux_sym_1867 1) (by hh) (by hh) e1).toC, ?_, ?_⟩
  · linear_combination e1 - i₀ * G.two
  · linear_combination -(i₁ + i₂ * t) * G.two
end AuxStruct114

end aux_sym_5167.AuxNs1900
