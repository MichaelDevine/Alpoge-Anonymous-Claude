import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs8
import Proofs.Norm.NormFinsetSumLe
import Proofs.Valuation.ValuationMatrixEq

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10109)
variable {g r : ℕ}

def pp : AuxStruct24 (g + r) →ₗ[ℤ] AuxStruct24 g := LinearMap.funLeft ℤ ℤ fun i => aux_sym_7858 g r (.inl i)
def aux_decl_299 : AuxStruct24 (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => aux_sym_7858 g r (.inr (.inl j))
def wt : AuxStruct24 (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => aux_sym_7858 g r (.inr (.inr j))
def aux_sym_8790 (g : ℕ) (w : Fin r → ℤ) : AuxStruct24 (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (aux_sym_7858 g r).symm
lemma aux_eq_lem_5151 {x y : AuxStruct24 (g + r)} (h1 : pp x = pp y) (h2 : aux_decl_299 x = aux_decl_299 y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (aux_sym_7858 g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma aux_eq_lem_9220 (a : AuxStruct24 g) : pp (aux_decl_220 a : AuxStruct24 (g + r)) = a := by ext i; simp [pp, aux_decl_220]
@[simp] lemma aux_eq_zero_lem_1077 (a : AuxStruct24 g) : aux_decl_299 (aux_decl_220 a : AuxStruct24 (g + r)) = 0 := by ext i; simp [aux_decl_299, aux_decl_220]
@[simp] lemma aux_eq_zero_lem_1434 (a : AuxStruct24 g) : wt (aux_decl_220 a : AuxStruct24 (g + r)) = 0 := by ext i; simp [wt, aux_decl_220]
@[simp] lemma aux_eq_zero_lem_1591 (w : Fin r → ℤ) : pp (aux_sym_8790 g w) = 0 := by ext i; simp [pp, aux_sym_8790]
@[simp] lemma aux_eq_zero_lem_906 (w : Fin r → ℤ) : aux_decl_299 (aux_sym_8790 g w) = 0 := by ext i; simp [aux_decl_299, aux_sym_8790]
@[simp] lemma aux_eq_lem_13966 (w : Fin r → ℤ) : wt (aux_sym_8790 g w) = w := by ext i; simp [wt, aux_sym_8790]
lemma aux_eq_lem_3063 (j : Fin r) : low ℤ g j = Pi.single (aux_sym_7858 g r (.inr (.inl j))) 1 := rfl
@[simp] lemma aux_lem_12510 (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, aux_eq_lem_3063]
@[simp] lemma aux_eq_zero_lem_1694 (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, aux_eq_lem_3063]
@[simp] lemma aux_eq_lem_1279 (j : Fin r) : aux_decl_299 (low ℤ g j) = Pi.single j 1 := by ext i; simp [aux_decl_299, aux_eq_lem_3063, Pi.single_apply]
lemma aux_eq_lem_14170 (a b : AuxStruct24 g) : (aux_decl_220 (a + b) : AuxStruct24 (g + r)) = aux_decl_220 a + aux_decl_220 b := aux_eq_lem_5151 (by simp) (by simp) (by simp)
lemma aux_eq_lem_16604 (a b : AuxStruct24 g) : (aux_decl_220 (a - b) : AuxStruct24 (g + r)) = aux_decl_220 a - aux_decl_220 b := aux_eq_lem_5151 (by simp) (by simp) (by simp)
lemma aux_eq_lem_4435 (a : AuxStruct24 g) : (aux_decl_220 (-a) : AuxStruct24 (g + r)) = -aux_decl_220 a := aux_eq_lem_5151 (by simp) (by simp) (by simp)
lemma aux_lem_891 : (aux_decl_220 0 : AuxStruct24 (g + r)) = 0 := aux_eq_lem_5151 (by simp) (by simp) (by simp)
lemma aux_eq_lem_2012 (k : ℤ) (a : AuxStruct24 g) : (aux_decl_220 (k • a) : AuxStruct24 (g + r)) = k • aux_decl_220 a :=
  aux_eq_lem_5151 (by rw [map_smul, aux_eq_lem_9220, aux_eq_lem_9220]) (by rw [map_smul, aux_eq_zero_lem_1077, aux_eq_zero_lem_1077, smul_zero])
    (by rw [map_smul, aux_eq_zero_lem_1434, aux_eq_zero_lem_1434, smul_zero])
lemma aux_sym_1297 (x y : AuxStruct24 (g + r)) : aux_sym_251 x y = aux_sym_251 (pp x) (pp y) + (wt x ⬝ᵥ aux_decl_299 y - aux_decl_299 x ⬝ᵥ wt y) := by
  rw [aux_eq_lem_7846, aux_eq_lem_7846, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma aux_eq_lem_3473 (a : AuxStruct24 g) (y : AuxStruct24 (g + r)) : aux_sym_251 (aux_decl_220 a) y = aux_sym_251 a (pp y) := by simp [aux_sym_1297]
lemma aux_eq_lem_12269 (a : AuxStruct24 g) (y : AuxStruct24 (g + r)) : aux_sym_251 y (aux_decl_220 a) = aux_sym_251 (pp y) a := by simp [aux_sym_1297]

structure aux_sym_10453 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : AuxStruct24 (g + r) → F) : Prop where
  pure : aux_sym_10109 h ζ fun a => u (aux_decl_220 a)
  even : ∀ a, u (-a) = u a
  aux_sym_5201 : ∀ a n, u (a + (2 * h) • aux_decl_220 n) = ζ (4 * h ^ 2 * aux_sym_178 n + 2 * h * aux_sym_251 (aux_decl_220 n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (aux_sym_251 d a) * u a
  aux_sym_4782 : ∃ s : (aux_sym_6975 g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : aux_sym_6975 g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * aux_sym_251 y (aux_decl_220 (aux_sym_106 e))) *
      (u (a + y + h • aux_decl_220 (aux_sym_106 e)) * u (b + y + h • aux_decl_220 (aux_sym_106 e)) * u (c + y + h • aux_decl_220 (aux_sym_106 e)) * u (d + y + h • aux_decl_220 (aux_sym_106 e)))
def aux_sym_6166 {F : Type} [CommRing F] (h : ℤ) (u : AuxStruct24 (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • aux_decl_220 e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F}
lemma aux_lem_5333 (S : SumStruct3 h ζ u) : aux_sym_10453 h ζ u := by
  refine ⟨S.pure, S.even, S.aux_sym_5201, fun a d h1 h2 => ?_, 0, by simpa using S.aux_sym_4782⟩
  have z : ∀ x y : AuxStruct24 (g + r), pp x = 0 → wt x = 0 → wt y = 0 → aux_sym_251 x y = 0 := fun x y a b c => by simp [aux_sym_1297, a, b, c]
  let H : AddSubgroup (AuxStruct24 (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (aux_sym_251 d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, aux_sym_9368, aux_sym_9616⟩ ⟨aux_sym_2778, y2, h_step_28263⟩
        refine ⟨by simp [x1, aux_sym_2778], by simp [aux_sym_9368, y2], fun a => ?_⟩
        rw [← add_assoc, h_step_28263, aux_sym_9616, aux_eq_lem_2747, z y x aux_sym_2778 y2 aux_sym_9368, add_zero, aux_eq_lem_9358, S.pure.aux_sym_7340]; ring
      neg_mem' := by
        rintro x ⟨x1, aux_sym_9368, aux_sym_9616⟩
        refine ⟨by simp [x1], by simp [aux_sym_9368], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, aux_sym_9616, S.even, aux_eq_lem_16438, aux_eq_lem_9258] }
  have e : d = ∑ j, aux_decl_299 d j • low ℤ g j := aux_eq_lem_5151
    (by simp only [map_sum, map_smul, aux_lem_12510, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, aux_eq_lem_1279]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, aux_eq_zero_lem_1694, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨aux_lem_12510 j, aux_eq_zero_lem_1694 j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma aux_sym_10453.aux_sym_110 (S : aux_sym_10453 h ζ u) (a : AuxStruct24 (g + r)) {d : AuxStruct24 (g + r)} (n : AuxStruct24 g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (aux_sym_251 d a) * u a := by
  have e : a + d = a + (d - (4 * h) • aux_decl_220 n) + (2 * h) • aux_decl_220 ((2 : ℤ) • n) := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
  have p : pp (d - (4 * h) • aux_decl_220 n) = 0 := by rw [map_sub, map_smul, aux_eq_lem_9220, h1, sub_self]
  rw [e, S.aux_sym_5201, S.low _ _ p (by rw [map_sub, map_smul, aux_eq_zero_lem_1434, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.aux_sym_7340,
    aux_eq_lem_16489, aux_eq_lem_2747, aux_eq_lem_3473 _ (_ - _), p]
  congr 1
  refine aux_eq_lem_14873 S.pure (2 * aux_sym_178 n) ?_
  simp only [aux_eq_lem_2012, aux_eq_lem_3595, aux_eq_lem_6916, aux_eq_zero_lem_278]; ring
lemma aux_sym_10453.map {F' : Type} [CommRing F'] (S : aux_sym_10453 h ζ u) (f : F →+* F') : aux_sym_10453 h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨of_ring_hom_lem_171 S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.aux_sym_5201, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.aux_sym_4782.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma aux_sym_10453.aux_sym_254 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : aux_sym_10453 h (fun n => f (ζ n)) fun a => f (u a)) : aux_sym_10453 h ζ u :=
  ⟨of_ring_hom_lem_185 f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.aux_sym_5201 a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.aux_sym_4782.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma aux_sym_10453.smul (S : aux_sym_10453 h ζ u) (κ : F) : aux_sym_10453 h ζ fun a => κ * u a :=
  ⟨aux_lem_15725 S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.aux_sym_5201]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.aux_sym_4782.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma aux_sym_6166.aux_lem_276 (H : aux_sym_6166 h u) : aux_sym_9078.aux_sym_6091.aux_sym_1148 h fun a => u (aux_decl_220 a) := fun a => (H (aux_decl_220 a)).imp fun m hm => by
  simpa only [aux_eq_lem_14170, aux_eq_lem_2012] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure aux_sym_2464 (h : ℤ) (φ ψ : AuxStruct24 (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  aux_sym_4782 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : AuxStruct24 g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • aux_decl_220 m) * φ (b + y + h • aux_decl_220 m) * φ (c + y + h • aux_decl_220 m) * φ (d + y + h • aux_decl_220 m)
  le : ∀ a m, φ (a + h • aux_decl_220 m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • aux_decl_220 m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : AuxStruct24 (g + r) → Γ}
lemma aux_sym_2464.aux_sym_4613 (T : aux_sym_2464 h φ ψ) (a b : AuxStruct24 (g + r)) (m : AuxStruct24 g) (e : b = a + h • aux_decl_220 m) : φ b ≤ ψ a := e ▸ T.le a m
lemma aux_sym_2464.aux_sym_9722 (T : aux_sym_2464 h φ ψ) (a b : AuxStruct24 (g + r)) (m : AuxStruct24 g) (e : b = -(a + h • aux_decl_220 m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma aux_sym_2464.aux_sym_5201 (T : aux_sym_2464 h φ ψ) (a : AuxStruct24 (g + r)) (n : AuxStruct24 g) : ψ (a + h • aux_decl_220 n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • aux_decl_220 n)
    rw [← hm]; exact T.aux_sym_4613 _ _ (n + m) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.aux_sym_4613 _ _ (m - n) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
lemma aux_sym_2464.aux_sym_191 (T : aux_sym_2464 h φ ψ) (a : AuxStruct24 (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.aux_sym_9722 _ _ (-m) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma aux_sym_2464.congr (T : aux_sym_2464 h φ ψ) {a b : AuxStruct24 (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.aux_sym_4613 _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma aux_sym_2464.aux_le_lem_7901 (T : aux_sym_2464 (2 * l) φ ψ) (X Y : AuxStruct24 (g + r)) (s : AuxStruct24 g) :
    (ψ (X + l • aux_decl_220 s) * ψ (Y + l • aux_decl_220 s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • aux_decl_220 s)
  obtain ⟨aux_sym_6544, h2⟩ := T.ex (Y + l • aux_decl_220 s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • aux_decl_220 s + (2 * l) • aux_decl_220 n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • aux_decl_220 s + (2 * l) • aux_decl_220 aux_sym_6544 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.aux_sym_4782 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.aux_sym_4613 0 (p + -p + (2 * l) • aux_decl_220 m) m (by module)
  have e2 := T.aux_sym_9722 (X - Y) (q + -p + (2 * l) • aux_decl_220 m) (n1 - aux_sym_6544 - m) (by rw [hp, hq]; (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  have aux_sym_7858 := T.aux_sym_9722 (X + Y) (-q + -p + (2 * l) • aux_decl_220 m) (s + n1 + aux_sym_6544 - m) (by rw [hp, hq]; (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  calc _ = ψ (X + l • aux_decl_220 s) * ψ (X + l • aux_decl_220 s) * ψ (Y + l • aux_decl_220 s) * ψ (Y + l • aux_decl_220 s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   aux_sym_7858
    _ = _ := by ac_rfl
lemma aux_sym_2464.aux_sym_2003 (T : aux_sym_2464 (2 * l) φ ψ) (X Y : AuxStruct24 (g + r)) :
    ∃ s : AuxStruct24 g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • aux_decl_220 s) * ψ (Y + l • aux_decl_220 s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨aux_sym_1112, h2⟩ := T.ex (X - Y)
  obtain ⟨aux_sym_9946, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + aux_sym_1112 + (2 : ℤ) • aux_sym_9946 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.aux_sym_4782 (X + Y + (2 * l) • aux_decl_220 m1) (X - Y + (2 * l) • aux_decl_220 aux_sym_1112) (0 + (2 * l) • aux_decl_220 aux_sym_9946)
    (0 + (2 * l) • aux_decl_220 aux_sym_9946) (-X - l • aux_decl_220 s) (by rw [hs]; (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.aux_le_lem_7901 X Y s)⟩
  have e1 := T.aux_sym_4613 (Y + l • aux_decl_220 s) (X + Y + (2 * l) • aux_decl_220 m1 + (-X - l • aux_decl_220 s) + (2 * l) • aux_decl_220 m) (m1 + m - s) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  have e2 := T.aux_sym_9722 (Y + l • aux_decl_220 s) (X - Y + (2 * l) • aux_decl_220 aux_sym_1112 + (-X - l • aux_decl_220 s) + (2 * l) • aux_decl_220 m) (-aux_sym_1112 - m) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  have aux_sym_7858 := T.aux_sym_9722 (X + l • aux_decl_220 s) (0 + (2 * l) • aux_decl_220 aux_sym_9946 + (-X - l • aux_decl_220 s) + (2 * l) • aux_decl_220 m) (-aux_sym_9946 - m) (by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module)
  calc _ ≤ ψ (Y + l • aux_decl_220 s) * ψ (Y + l • aux_decl_220 s) * ψ (X + l • aux_decl_220 s) * ψ (X + l • aux_decl_220 s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) aux_sym_7858) aux_sym_7858
    _ = _ := by rw [sq]; ac_rfl

lemma aux_sym_2464.aux_decl_369 (T : aux_sym_2464 (2 * l) φ ψ) (hl : Odd l) (aux_sym_7933 : 0 < l) (q : AuxStruct24 (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • aux_decl_220 c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • aux_decl_220 c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (aux_decl_220 a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : AuxStruct24 (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [aux_lem_891] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := aux_sym_10211 (fun a : AuxStruct24 g × Set.Icc (-l) l => Additive.ofMul (p (aux_decl_220 a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => aux_lem_13734 (fun a => Additive.ofMul (p (aux_decl_220 a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : aux_decl_220 (a + (2 * l) • n) + μ.1 • q = aux_decl_220 a + μ.1 • q + (2 * l) • aux_decl_220 n := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
        simp only [p, this, T.aux_sym_5201]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • aux_decl_220 a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.aux_sym_2003 ((l - k) • aux_decl_220 a + (ν + δ) • q) ((-k) • aux_decl_220 a + ν • q)
      have e1 : (l - k) • aux_decl_220 a + (ν + δ) • q + ((-k) • aux_decl_220 a + ν • q) = aux_decl_220 a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • aux_decl_220 a + (ν + δ) • q - ((-k) • aux_decl_220 a + ν • q) = l • aux_decl_220 a + δ • q := by module
      have aux_sym_7858 : (l - k) • aux_decl_220 a + (ν + δ) • q + l • aux_decl_220 s = aux_decl_220 ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
      have aux_sym_755 : (-k) • aux_decl_220 a + ν • q + l • aux_decl_220 s = aux_decl_220 ((-k) • a + l • s) + ν • q := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
      rw [e1, e2, aux_sym_7858, aux_sym_755] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, aux_sym_9071, aux_sym_9878⟩, ⟨(-k) • a + l • s, ν, aux_sym_6544, aux_sym_1186⟩, ?_⟩
      have : p (aux_decl_220 a + μ • q) * p (l • aux_decl_220 a + δ • q) * p 0 * p 0 =
          (p (aux_decl_220 ((l - k) • a + l • s) + (ν + δ) • q) * p (aux_decl_220 ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [aux_sym_6223, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (aux_decl_220 a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (aux_decl_220 a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma aux_sym_2464.shift (T : aux_sym_2464 (2 * l) φ ψ) (aux_sym_7933 : l ≠ 0) (G : ∀ a, ψ (aux_decl_220 a) = 1) (P : AuxStruct24 (g + r)) (a : AuxStruct24 g) :
    ψ (P + aux_decl_220 a) = ψ P := by
  have z : ψ 0 = 1 := aux_lem_891 (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := aux_lem_12891 (fun a => ψ (P + aux_decl_220 a)) (N := 2 * l) (by omega) fun a n => by
    rw [aux_eq_lem_14170, aux_eq_lem_2012, ← add_assoc, T.aux_sym_5201]
  have k : ∀ a, ψ (P + aux_decl_220 a) = ψ (P + aux_decl_220 b) := fun a => by
    have := T.aux_le_lem_7901 (P + aux_decl_220 b) (aux_decl_220 (a - b)) 0
    rw [aux_lem_891, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + aux_decl_220 b + aux_decl_220 (a - b) = P + aux_decl_220 a by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module, show P + aux_decl_220 b - aux_decl_220 (a - b) = P + aux_decl_220 (b - (a - b)) by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, aux_lem_891, add_zero]
lemma aux_sym_2464.aux_eq_lem_16482 (T : aux_sym_2464 (2 * l) φ ψ) (aux_sym_7933 : l ≠ 0) (G : ∀ a, ψ (aux_decl_220 a) = 1) {a b : AuxStruct24 (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift aux_sym_7933 G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma aux_sym_2464.aux_sym_9137 (T : aux_sym_2464 (2 * l) φ ψ) (aux_sym_7933 : l ≠ 0) (G : ∀ a, ψ (aux_decl_220 a) = 1) : aux_sym_6353 (fun a => aux_sym_6360 (ψ a)) 0 := by
  have z : ψ 0 = 1 := aux_lem_891 (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, aux_sym_6360 (ψ (P + Q)) + aux_sym_6360 (ψ (P - Q)) = aux_sym_6360 (ψ P) + aux_sym_6360 (ψ P) + aux_sym_6360 (ψ Q) + aux_sym_6360 (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.aux_sym_2003 P Q
    rw [← aux_eq_lem_2012, T.shift aux_sym_7933 G, T.shift aux_sym_7933 G, z, mul_one, mul_one] at hs
    rw [← aux_lem_10854 (T.ne _) (T.ne _), hs, aux_lem_27474 (mul_ne_zero (T.ne _) (T.ne _)), aux_lem_10854 (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.aux_sym_191], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma aux_sym_2464.pow (T : aux_sym_2464 (2 * l) φ ψ) (aux_sym_7933 : l ≠ 0) (G : ∀ a, ψ (aux_decl_220 a) = 1) (P : AuxStruct24 (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← aux_sym_5371 (T.ne _) n0, aux_lem_27474 (T.ne P)]; simpa using (T.aux_sym_9137 aux_sym_7933 G).mul P n
  · rw [← aux_sym_5371 n0 (T.ne _), aux_lem_27474 (T.ne P)]; simpa using (T.aux_sym_9137 aux_sym_7933 G).aux_sym_191.mul P n
def aux_sym_6534 (o : aux_sym_6554 r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma aux_eq_lem_12499 (o : aux_sym_6554 r) (j : Fin r) : (aux_sym_6534 o j : ℚ) = aux_sym_317 o j := by
  rcases o with _ | p <;> simp [aux_sym_6534, aux_sym_317]
lemma aux_eq_lem_10087 (i : Fin r) : ∃ o, aux_sym_6534 o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [aux_sym_6534, Pi.single_apply]⟩
lemma aux_eq_lem_4948 {i i' : Fin r} (h : i ≠ i') : ∃ o, aux_sym_6534 o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [aux_sym_6534, Pi.single_apply]
lemma aux_sym_2464.all (T : aux_sym_2464 (2 * l) φ ψ) (aux_sym_7933 : l ≠ 0) (G : ∀ a, ψ (aux_decl_220 a) = 1) (G' : ∀ o, ψ (aux_sym_8790 g (aux_sym_6534 o)) = 1)
    (a : AuxStruct24 (g + r)) : ψ a = 1 := by
  have Q := T.aux_sym_9137 aux_sym_7933 G
  have h1 : ∀ i, aux_sym_6360 (ψ (aux_sym_8790 g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := aux_eq_lem_10087 i; rw [← e, G', aux_sym_1385]
  have h2 : ∀ i i', i ≠ i' → aux_sym_6360 (ψ (aux_sym_8790 g (Pi.single i 1) + aux_sym_8790 g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := aux_eq_lem_4948 c
    rw [T.aux_eq_lem_16482 aux_sym_7933 G (b := aux_sym_8790 g (aux_sym_6534 o)) (by simp [e]), G', aux_sym_1385]
  rw [T.aux_eq_lem_16482 aux_sym_7933 G (b := ∑ i, wt a i • aux_sym_8790 g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, aux_eq_lem_13966]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← aux_sym_5371 (T.ne _) one_ne_zero, aux_sym_1385]
    simpa only [add_zero, smul_zero] using Q.aux_sym_39 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← aux_sym_5371 one_ne_zero (T.ne _), aux_sym_1385, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.aux_sym_191.aux_sym_39 _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F}
lemma aux_sym_10453.aux_decl_176 (S : aux_sym_10453 h ζ u) (H : aux_sym_6166 h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, aux_sym_2464 h (fun a => v (u a)) ψ := by
  have z := aux_eq_lem_8904 v S.pure h0
  choose m hm using fun a => aux_lem_12891 (fun m => v (u (a + h • aux_decl_220 m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • aux_decl_220 (m + (2 : ℤ) • n) = a + h • aux_decl_220 m + (2 * h) • aux_decl_220 n := by (try simp only [aux_eq_lem_14170, aux_eq_lem_16604, aux_eq_lem_4435, aux_eq_lem_2012, aux_lem_891]); module
    rw [this, S.aux_sym_5201, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • aux_decl_220 (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : aux_sym_6975 g → Fin 2 => v (u (a + y + h • aux_decl_220 (aux_sym_106 m))) *
      v (u (b + y + h • aux_decl_220 (aux_sym_106 m))) * v (u (c + y + h • aux_decl_220 (aux_sym_106 m))) * v (u (d + y + h • aux_decl_220 (aux_sym_106 m)))
    refine ⟨aux_sym_106 m, ?_⟩
    have := congrArg v (S.aux_sym_4782.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end aux_sym_2832.aux_sym_6397
