import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Finset.FinsetCardSumEq4
import Proofs.MvPolynomial.MvpolyMatrixSumIff
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixLinearMap2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.Matrix.MatrixRingHomComplex4
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs5570
open aux_sym_1701 Matrix
open AuxNs2092.K (aux_sym_6119)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : aux_sym_9092 n → k} (h : AuxNs5024 r e θ)
theorem aux_sym_2364 (b : aux_sym_6119 n 4) : 4 • aux_sym_9366 b ∈ AuxStruct291 n := MvpolyMatrixNs52.aux_mem_lem_1292 (by norm_num) b
theorem aux_decl_421 : aux_sym_9366 (0 : aux_sym_6119 n 4) = 0 := by ext <;> simp [aux_sym_9366]
theorem aux_decl_149 (x : aux_sym_9092 n) : aux_sym_4960 0 x = 0 := by simp [aux_sym_4960]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, MvpolyMatrixNs4.aux_eq_lem_5100 h, mul_one]
theorem aux_sym_6762 (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (MvpolyMatrixNs52.aux_ne_zero_lem_812 h _ t).1, ← MvpolyMatrixNs4.aux_eq_lem_5100 h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : aux_sym_9092 n} (m : 4 • c ∈ AuxStruct291 n) (a : aux_sym_9092 n) (b : aux_sym_6119 n 4) :
    aux_sym_10744 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + aux_sym_4960 (4 • a) (4 • c) + 2 * aux_sym_4960 (aux_sym_9366 b) (4 • c)) * aux_sym_10744 4 e θ a b := by
  unfold aux_sym_10744
  rw [smul_add, add_right_comm (4 • a), h.aux_sym_5201 _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + aux_sym_9366 b)) ?_
  simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, LinearMap.add_apply]
  ring
theorem aux_sym_10405 {a : aux_sym_9092 n} {N : ℕ} (u : N • a ∈ AuxStruct291 n) (m : ℕ) : aux_sym_10744 4 e θ ((m + N) • a) = aux_sym_10744 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := MvpolyMatrixNs52.aux_lem_12502 (MvpolyMatrixNs52.aux_sym_208.1 u).1 (MvpolyMatrixNs52.aux_sym_208.1 u).2
  obtain ⟨y, hy⟩ := MvpolyMatrixNs52.aux_lem_21247 (aux_sym_2364 b) u
  have w := MvpolyMatrixNs4.aux_eq_lem_6906 a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + aux_sym_4960 (4 • m • a) (4 • N • a) + 2 * aux_sym_4960 (aux_sym_9366 b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, MvpolyMatrixNs4.aux_sym_3256 h, one_mul]
theorem aux_sym_47 {g : k → k} (aux_sym_7426 : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n} (A : aux_sym_2950.aux_decl_536 e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ AuxStruct291 n → U a - a ∈ AuxStruct291 n) {a : aux_sym_9092 n} (u : N • a ∈ AuxStruct291 n) : g ∘ aux_sym_10744 4 e θ a = aux_sym_10744 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • aux_sym_9366 b ∈ AuxStruct291 n := MvpolyMatrixNs52.up (Dvd.dvd.mul_right (by norm_num) N) (aux_sym_2364 b)
  have pa : (32 * N) • 4 • a ∈ AuxStruct291 n := by
    rw [smul_comm]
    exact nsmul_mem (MvpolyMatrixNs52.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + aux_sym_9366 b) ∈ AuxStruct291 n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ AuxStruct291 n, U (aux_sym_9366 b) = aux_sym_9366 b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • aux_sym_9366 b) (by rw [show 32 • (8 : ℚ)⁻¹ • aux_sym_9366 b = 4 • aux_sym_9366 b by module]; exact aux_sym_2364 b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := MvpolyMatrixNs52.aux_lem_12502 (MvpolyMatrixNs52.aux_sym_208.1 m).1 (MvpolyMatrixNs52.aux_sym_208.1 m).2
  obtain ⟨y, hy⟩ := MvpolyMatrixNs52.aux_lem_21247 (aux_sym_2364 b) m
  have w := MvpolyMatrixNs4.aux_eq_lem_6906 l (U a)
  rw [Function.comp_apply]
  unfold aux_sym_10744
  rw [aux_sym_7426, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.aux_sym_5201 _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + aux_sym_9366 b)) (ev h (32 * z + y) ?_)
  · simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem aux_sym_6144 [CharZero k] {i : aux_sym_6119 n 4} (i0 : i ≠ 0) : ∑ j : aux_sym_6119 n 4, e (2 * aux_sym_4960 (aux_sym_9366 i) (4 • aux_sym_9366 j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : aux_sym_6119 n 4, e (2 * aux_sym_4960 (aux_sym_9366 i) (4 • aux_sym_9366 j)) ≠ 1 := by
    by_contra! q
    have d := fun x => aux_decl_262 (aux_sym_9366 i).1 (aux_sym_9366 i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => aux_sym_8482 h.add h.one m ?_) (funext fun x => not_not.1 fun m => aux_sym_8482 h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (aux_sym_626 _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (aux_sym_626 _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, MvpolyMatrixNs4.aux_sym_3256 h, a]
  refine sum_lem_43 (χ := fun j : aux_sym_6119 n 4 => e (2 * aux_sym_4960 (aux_sym_9366 i) (4 • aux_sym_9366 j))) (fun a b => ?_) q
  have m : aux_sym_9366 (a + b) - (aux_sym_9366 a + aux_sym_9366 b) ∈ AuxStruct291 n := MvpolyMatrixNs52.aux_sym_208.2 ⟨fun x => aux_sym_10046 (a.1 x) (b.1 x), fun x => aux_sym_10046 (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := MvpolyMatrixNs52.aux_lem_21247 (aux_sym_2364 i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [MvpolyMatrixNs4.aux_eq_lem_9959, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end aux_sym_3085.P.AuxNs5570

open aux_sym_3085.P.AuxNs5570 aux_sym_1701 Matrix in
theorem aux_sym_3085.P.aux_sym_3592 (aux_sym_8060 : aux_sym_3085.auxDef_2992) : aux_sym_3085.algHomDef_233 := by
  intro g e W c ε θ aux_sym_5355 k lv
  have c0 : c ≠ 0 := fun z => aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) (by norm_num) (aux_sym_152 0) (funext fun b => by rw [aux_sym_4240.aux_sym_2264.aux_eq_lem_931 aux_sym_5355, z, zero_mul]; rfl)
  have h : AuxNs5024 2 ε θ := AuxNs5024.aux_lem_51 e.injective (RingHom.id _) c0 (by simpa only [aux_sym_5355.ex, ← aux_sym_5355.aux_sym_5344] using aux_lem_20576 aux_sym_5355.sg two_ne_zero)
  refine ⟨⟨(aux_sym_8060 g e W c ε θ aux_sym_5355).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => aux_sym_9366 ((Fintype.equivFin (AuxNs2092.K.aux_sym_6119 (Fin g) 4)).symm j), Fintype.card_pos,
    by convert aux_decl_368 g, fun a i => ⟨a + (4 : ℚ)⁻¹ • aux_sym_9366 i, _, aux_sym_6762 h (aux_sym_4960 (aux_sym_9366 i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => aux_sym_47 h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := AuxNs4764.aux_lem_29426 a
    exact AuxNs5570.fin n (aux_sym_10405 h u)
  · obtain ⟨N, n, u⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨M, m, v⟩ := AuxNs4764.aux_lem_29426 b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => aux_sym_47 h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (MvpolyMatrixNs52.up (dvd_mul_right N M) u) x) (zsmul_mem (MvpolyMatrixNs52.up (dvd_mul_left M N) v) y)
  · unfold aux_sym_10744
    rw [aux_decl_421, show 4 • (a + (4 : ℚ)⁻¹ • aux_sym_9366 i) = 4 • a + aux_sym_9366 i by module, add_zero, aux_decl_149, MvpolyMatrixNs4.aux_sym_3256 h, one_mul]
  · generalize (Fintype.equivFin (AuxNs2092.K.aux_sym_6119 (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • aux_sym_9366 (E j)).1 ⬝ᵥ (4 • aux_sym_9366 (E j)).2 + aux_sym_4960 (4 • a) (4 • aux_sym_9366 (E j)))) * aux_sym_10744 4 ε θ (a + aux_sym_9366 (E j)) i =
        (∑ j : AuxNs2092.K.aux_sym_6119 (Fin g) 4, ε (2 * aux_sym_4960 (aux_sym_9366 i) (4 • aux_sym_9366 j))) * aux_sym_10744 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (aux_sym_2364 _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * aux_sym_4960 (aux_sym_9366 i) (4 • aux_sym_9366 j)) * aux_sym_10744 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => aux_sym_6762 h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [aux_sym_6144 h n, zero_mul])⟩
    simp only [aux_decl_421, aux_decl_149, mul_zero, MvpolyMatrixNs4.aux_sym_3256 h, Finset.sum_const, Finset.card_univ, nsmul_one]
