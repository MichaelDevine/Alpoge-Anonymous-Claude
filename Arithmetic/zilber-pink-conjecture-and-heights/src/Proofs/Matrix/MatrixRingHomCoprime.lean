import Proofs.Polynomial.PolyMatrixDet61
import Proofs.Matrix.MatrixLinearMapLocalRingMem6
import Proofs.Matrix.MatrixSubring

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_7508
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (AuxNs1249)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def AuxStruct101 (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def aux_sym_3505 (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : aux_sym_5046 n F, AuxStruct101 O k ∧ AuxStruct101 O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem AuxStruct101.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : AuxStruct101 O g) (v : AuxStruct101 O h) : AuxStruct101 O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem AuxStruct101.add {g h : Matrix a b F} (u : AuxStruct101 O g) (v : AuxStruct101 O h) : AuxStruct101 O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem AuxStruct101.aux_sym_60 {g h : Matrix a b F} (u : AuxStruct101 O g) (v : AuxStruct101 O h) : AuxStruct101 O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem AuxStruct101.smul {g : Matrix a b F} (u : AuxStruct101 O g) {x : F} (h : x ∈ O) : AuxStruct101 O (x • g) := fun i j => mul_mem h (u i j)
theorem aux_lem_11448 {d : Fin n → F} (h : ∀ i, d i ∈ O) : AuxStruct101 O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem aux_lem_851 : AuxStruct101 O (1 : aux_sym_5046 n F) := aux_lem_11448 fun _ => one_mem _
theorem aux_sym_3505.aux_sym_169 : aux_sym_3505 O E E := ⟨1, 1, aux_lem_851, aux_lem_851, one_mul _, (Matrix.one_mul _).symm⟩
theorem aux_sym_3505.symm : aux_sym_3505 O E E' → aux_sym_3505 O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem aux_sym_3505.trans : aux_sym_3505 O E E' → aux_sym_3505 O E' E'' → aux_sym_3505 O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem aux_sym_3505.mul [Fintype b] (h : aux_sym_3505 O E E') (g : Matrix b c F) : aux_sym_3505 O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem aux_sym_3505.smul (h : aux_sym_3505 O E E') (x : F) : aux_sym_3505 O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem aux_sym_3505.aux_decl_336 {x : F} (z : x ≠ 0) (h : aux_sym_3505 O (x • E) (x • E')) : aux_sym_3505 O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem of_ring_hom_lem_118 {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : aux_sym_5046 n W} (u : IsUnit k) : aux_sym_3505 O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : aux_sym_5046 n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : AuxStruct101 O (A * diagonal x * A')) :
    AuxStruct101 O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, AuxStruct101 O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact aux_lem_851.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | AuxStruct101 O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := AuxStruct101.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := AuxStruct101.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : AuxNs4060 n l} {μ : Fin l → ℤ}
variable (H μ F) in
def aux_sym_1158 (w : ℤ) : aux_sym_5046 n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem aux_lem_12190 (γ : AuxStruct77 H O.toSubring) (h : aux_sym_10576 H.L g) (e : g * g' = 1) (u : AuxStruct101 O g) : AuxStruct101 O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261).exists_left_inv
  have k' : κ.map O.toSubring.subtype * aux_sym_9261 H.L F = 1 := by
    rw [← aux_sym_4504.aux_sym_6424.aux_eq_lem_6327 O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.aux_sym_9261 e, mul_assoc, mul_assoc, e, mul_one]
  exact AuxStruct101.mul (fun i j => (κ i j).2) (AuxStruct101.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem aux_sym_5325 (γ : AuxNs1249 H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : aux_sym_10576 H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : AuxStruct101 O g)
    (e1 : A = g * g') (h1 : AuxStruct101 O (A * aux_sym_1158 F H μ 1 * A')) (h2 : AuxStruct101 O (A * aux_sym_1158 F H (-μ) 1 * A')) :
    ∃ m m', aux_sym_10576 H.L m' ∧ m' * m = 1 ∧ m' ∈ AuxStruct242 H F (aux_sym_1389 ⊤ μ) ∧ AuxStruct101 O (A * m) ∧ AuxStruct101 O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).toAuxStruct77
  have hP : ∀ j, AuxStruct101 O (A * aux_sym_1158 F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, aux_sym_1158, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (aux_lem_851.aux_sym_60 h1).aux_sym_60 h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, aux_sym_1158, aux_sym_1158, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, aux_sym_6612, r1, -⟩ := γ.aux_sym_8325.refine μ
  obtain ⟨k', hk', aux_sym_2730, -⟩ := δ.aux_lem_3476 hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.aux_sym_5282 (μ := ρ) (fun i a _ => aux_sym_6612 i a) hk'
  have z : ∀ v ∈ aux_sym_1389 ⊤ μ, v ∈ (⊤ : AuxStruct24 l) ∧ v ⬝ᵥ μ = 0 := fun v => aux_sym_10.aux_iff_lem_1787.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.aux_eq_lem_5765 z (mul_mem (δ.aux_le_lem_4764 z (fun v a b => aux_sym_10.aux_iff_lem_1787.2 ⟨a, b⟩) r1 hu) (δ.aux_mem_lem_222 z (aux_lem_7219 ht)))
  obtain ⟨k₁, hk₁, aux_sym_5336, -⟩ := δ.aux_lem_3476 hk₀
  obtain ⟨m', hm', m1, aux_sym_1112⟩ := δ.aux_lem_3476 hm
  have b : AuxStruct101 O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← aux_sym_5336, ← mul_assoc (u * t), ← mul_assoc g', aux_sym_2730, one_mul]
    exact ia.mul (aux_mem_lem_2079 γ.two hk₁)
  have c1 : ∀ s, aux_sym_1158 F H μ s * m = m * aux_sym_1158 F H μ s := fun s => Matrix.ext fun i j => by
    rw [aux_sym_1158, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ aux_sym_1389 ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [aux_sym_10.aux_mem_lem_1235 hm i j c, zero_mul, zero_mul]
  have aux_sym_7635 : AuxStruct101 O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [aux_sym_1158, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.aux_sym_2245.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.aux_le_lem_5300 hm').1, aux_sym_1112, aux_sym_10.aux_mem_lem_1235 hm', aux_sym_7635, aux_lem_12190 γ.toAuxStruct77 (h.mul (δ.aux_le_lem_5300 hm).1) (aux_sym_10.aux_eq_lem_16063 e m1) aux_sym_7635⟩
def aux_sym_9353 : Prop := aux_sym_4504.auxDef_4276 fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → AuxStruct77 H O.toSubring ∧ ∀ A A' : aux_sym_5046 n F, aux_sym_10576 H.L A → A * A' = 1 →
    AuxStruct101 O (A * aux_sym_1158 F H μ 1 * A') → AuxStruct101 O (A * aux_sym_1158 F H (-μ) 1 * A') →
    ∃ m m', aux_sym_10576 H.L m' ∧ m' * m = 1 ∧ m' ∈ AuxStruct242 H F (aux_sym_1389 ⊤ μ) ∧ AuxStruct101 O (A * m) ∧ AuxStruct101 O (m' * A')
theorem aux_sym_3824 : aux_sym_9353 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := aux_lem_11768 n l H σ
  obtain ⟨c', h'⟩ := aux_sym_10.aux_lem_11270 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := aux_sym_10.aux_eq_lem_11576 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toAuxStruct77, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact aux_sym_5325 γ w a e (aux_sym_8422 (γ.map O.toSubring.subtype).two ▸ hk) (AuxStruct101.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem aux_lem_23554 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (aux_sym_4494 : Function.Injective f) {M : aux_sym_5046 n R}
    (h : aux_sym_10576 H.L (f.mapMatrix M)) : aux_sym_10576 H.L M :=
  aux_lem_1673 fun i => sub_eq_zero.1 (Matrix.map_injective aux_sym_4494 (show f.mapMatrix _ = f.mapMatrix _ by rw [of_ring_hom_lem_21, h, sub_self, map_zero]))

end aux_sym_6671.aux_sym_6390.aux_sym_7508
