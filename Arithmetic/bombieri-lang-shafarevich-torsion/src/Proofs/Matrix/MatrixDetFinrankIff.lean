import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.NumberField.NumberFieldMvpolyMatrixLe3
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace aux_sym_3085.P.AuxNs2189

theorem aux_sym_5862 {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem aux_le_lem_5474 (hk : aux_sym_7685) {ι : Type} [Fintype ι] {k : aux_sym_789} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : aux_sym_9773 k u) (aux_sym_6589 : aux_sym_9773 k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : aux_sym_9773 k (fun l => c * aux_sym_4751 (aux_sym_176 a u) (aux_sym_176 b v) (j l)) ∧ ht (fun l => c * aux_sym_4751 (aux_sym_176 a u) (aux_sym_176 b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, aux_sym_7635, d, d0, rfl⟩ := hu
    obtain ⟨y', aux_sym_4725, d', h_step_42966, rfl⟩ := aux_sym_6589
    refine ⟨fun l => aux_sym_4751 (aux_sym_176 a y) (aux_sym_176 b y') (j l), fun l => mul_mem (prod_mem fun s _ => aux_sym_7635 _) (prod_mem fun s _ => aux_sym_4725 _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ h_step_42966), funext fun l => ?_⟩
    simp only [aux_sym_4751, aux_sym_176, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → aux_sym_176 e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * aux_sym_4751 (aux_sym_176 a u) (aux_sym_176 b v) (j l)) u).2.1 (fun l => aux_sym_4751 (aux_sym_176 a u) (aux_sym_176 b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (aux_sym_4751 (aux_sym_176 a u) (aux_sym_176 b v)) fun l => aux_sym_4751 (aux_sym_176 a u) (aux_sym_176 b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (aux_sym_176 a u) (aux_sym_176 b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (aux_sym_7120 : cardDef_32) (aux_sym_6351 : auxDef_6918) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : aux_sym_4778 ι} (aux_sym_3044 : aux_decl_75 x L) {S : Set T}
    (dense : ∀ b, b ∈ aux_decl_224 x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ aux_sym_7815 S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ aux_sym_6047 e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ aux_sym_6047 e x, (∀ a ∈ aux_sym_7815 S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ aux_sym_176 e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, aux_sym_176]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ aux_sym_4751 (aux_sym_176 e (x a)) (aux_sym_176 0 (x a)) = p ⬝ᵥ aux_sym_176 e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, aux_sym_4751, aux_sym_176]
    have := aux_sym_7120 ι ι T x x L L e 0 (fun J => p J.1) S aux_sym_3044 aux_sym_3044 fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := aux_sym_6351 T _ _ _ univ (aux_sym_5862 _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end aux_sym_3085.P.AuxNs2189
open aux_sym_3085 aux_sym_3085.P.AuxNs2189

theorem aux_sym_3085.P.aux_sym_2793 (aux_sym_7488 : auxDef_8356) (hk : aux_sym_7685) (ql : AuxNs300) (mod : auxDef_229) (aux_sym_3716 : auxDef_10684) (aux_sym_7120 : cardDef_32) (aux_sym_9845 : auxDef_3369) (aux_sym_2228 : auxDef_4219) (aux_sym_6351 : auxDef_6918) (aux_sym_7988 : cardDef_63) (aux_sym_3986 : auxDef_11769) (aux_sym_2923 : matrixDetFinrankDef) : aux_sym_3085.finrankDef_78 := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, aux_sym_4540, hS, hU⟩ aux_sym_5944 dense
  obtain ⟨L, G, eq, aux_sym_543, -⟩ := mod ι T D k R β x ξ τ M
  have h_step_38708 := ql T _ (aux_sym_3716 ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, aux_sym_3549, ex⟩ := eq.exact
  have aux_sym_3044 : aux_decl_75 x (c₀ • L) := M.ext _ ex
  have aux_sym_9241 : ∀ i, AuxStruct101 k ((c₀ • L) i) := fun i j => mul_mem aux_sym_3549 (eq.aux_sym_9241 i j)
  generalize c₀ • L = L' at aux_sym_3044 aux_sym_9241
  have aux_sym_2256 : aux_sym_4500 x (aux_sym_8248 2 R) := aux_sym_2228 ι T D k R β x ξ τ M
  have c1 := aux_sym_7488.2.1 2 R
  have aux_sym_10146 := (aux_sym_7488.2.2.1 2 R _ le_rfl).trans (aux_sym_7488.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize aux_sym_8248 2 R = C at aux_sym_2256 c1 aux_sym_10146
  generalize aux_sym_8248 4 R = aux_sym_8862 at aux_sym_10146 ⊢
  have aux_sym_10046 := (aux_decl_324 (by omega)).trans aux_sym_10146
  clear aux_sym_10146
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have aux_sym_8426 : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have aux_sym_5989 : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, aux_sym_5952, hN, hK⟩ := aux_sym_373 R C Z (by omega) c1 aux_sym_8426
  have aux_sym_2847 : card ι ≤ R := by omega
  obtain ⟨aux_sym_10299, aux_sym_5442⟩ := aux_sym_7988 ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J aux_sym_3044.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := aux_sym_5442 one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) aux_sym_2847).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := aux_sym_2256 ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have aux_sym_3718 : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans aux_sym_5952
  generalize 4 ^ ν = s at aux_sym_5952 hN hK hr hc s0 aux_sym_3718
  have h_step_29621 : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc h_step_29621
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := den aux_sym_7120 aux_sym_6351 aux_sym_3044 dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ aux_sym_8862 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) aux_sym_2847)) 2).trans ((hK _ h_step_29621).trans (Nat.pow_le_pow_right (by omega) aux_sym_10046))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = aux_sym_4596 at aux_sym_3055 n1
  generalize 2 ^ ν = n at hc n1 n0
  have aux_sym_6544 : ((n : ℝ) * aux_sym_4596) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ aux_sym_9773 k (x a) :=
    ⟨{ carrier := {a | aux_sym_9773 k (x a)}
       add_mem' := fun a b => ((aux_sym_9845 ι T x L' aux_sym_3044).2 k aux_sym_9241 _ _ a b).1
       zero_mem' := aux_sym_543
       neg_mem' := fun a => by
         have := ((aux_sym_9845 ι T x L' aux_sym_3044).2 k aux_sym_9241 _ _ aux_sym_543 a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, aux_sym_9773 k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have aux_sym_1323 := h_step_38708.2.2 S aux_sym_4596 t t0 (fun b hb => (hS b hb).2) a (aux_sym_3055 ha)
    have aux_sym_1492 := h_step_38708.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at aux_sym_1492
    obtain ⟨l, -, hl, rfl⟩ := aux_sym_3055 ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have aux_sym_4257 : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have aux_sym_9620 := (mul_le_mul_of_nonneg_left aux_sym_1323 (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right aux_sym_4257 (by positivity))
    rw [← mul_assoc, ← mul_pow] at aux_sym_9620
    linarith [hU (n' • l.sum)]
  have aux_sym_3558 : AuxNs188 x := aux_sym_94 M.aux_sym_5331.aux_sym_4779
  obtain ⟨i0, aux_sym_7635, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have aux_sym_517 : (fun z => x z i0) ≠ 0 := by simpa using aux_sym_3240 x M.aux_sym_5331.lin ne.symm 0
  have h_step_32073 : ∀ d : Q, (fun z => x z aux_sym_7635 - d * x z i0) ∈ aux_sym_6047 1 x := fun d => by
    have := (aux_sym_6047 1 x).sub_mem (aux_sym_3686 aux_sym_7635) ((aux_sym_6047 1 x).smul_mem d (aux_sym_3686 i0))
    exact this
  obtain ⟨φ, v, aux_sym_6589⟩ := aux_decl_794
  have aux_sym_9569 := fun d : Q => aux_lem_8890 aux_sym_3558 (h_step_32073 d) (aux_sym_3686 i0) K0
  rw [hK0] at aux_sym_9569
  obtain ⟨p, -, ρ, aux_sym_9724, aux_sym_1756, aux_sym_9892⟩ := aux_sym_8326 {a ∈ W | x a i0 ≠ 0} (aux_sym_2416.subset fun a m => m.1) (fun a => φ (x a aux_sym_7635 / x a i0))
    (fun Y => ∃ g ∈ aux_sym_6047 (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (aux_sym_9569 0).1, (aux_sym_9569 0).2 (aux_sym_3240 x M.aux_sym_5331.lin ne 0) aux_sym_517, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (aux_sym_9569 (x p aux_sym_7635 / x p i0)).1, (aux_sym_9569 _).2 (aux_sym_3240 x M.aux_sym_5331.lin ne _) aux_sym_517, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 aux_sym_8244 using hY
    have q := prod_lem_85 aux_sym_3558 (aux_sym_3686 i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 aux_sym_517 g2 (aux_sym_9490 _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (aux_sym_8244 o a ho))
  replace aux_sym_1756 := fun g m q => by_contra fun q' => aux_sym_1756 ⟨g, m, q', q⟩
  replace aux_sym_9892 := fun g m q => by_contra fun q' => aux_sym_9892 ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', aux_sym_5656, aux_sym_7331, d1, d2, sp⟩ := aux_sym_6351 T _ _ _ _ (aux_sym_5862 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => aux_sym_1756 g (hc.le m)) fun g m => aux_sym_9892 g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := aux_sym_212 aux_sym_3558 (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (h_step_32073 (x p aux_sym_7635 / x p i0)) (aux_sym_3686 i0) aux_sym_517 (fun g m => sp g (hc.ge m))
    fun g m q => aux_sym_9892 g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a aux_sym_7635 - x p aux_sym_7635 / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a aux_sym_7635 / x a i0) - φ (x p aux_sym_7635 / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, aux_sym_6589, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) aux_sym_7635 - x p aux_sym_7635 / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (aux_sym_7331 q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (aux_sym_7331 q).1.2 _
  have up : ∀ q, v (((x (z' q) aux_sym_7635 - x p aux_sym_7635 / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (aux_sym_7331 q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_7331 q).2.2 _
  have E := aux_sym_3986 v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (aux_sym_6047 k' x)) ((ρ ^ (A * s)) ^ finrank Q (aux_sym_6047 k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (aux_sym_7331 q).1, (aux_sym_7331 q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (aux_sym_7331 q).2, (aux_sym_7331 q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := aux_sym_10405 I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have aux_sym_10448 : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      aux_sym_7622 v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have aux_sym_8244 := fun q => aux_le_lem_5474 hk (aux_sym_3044.ne _) (aux_sym_3044.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((aux_sym_2923 k r Z _ fd aux_sym_5989 d fun q => (aux_sym_8244 q).1).2 φ v aux_sym_6589).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (aux_sym_8244 q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast aux_sym_3718
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ aux_sym_332 (k' + A * s) x univ := by
    have a := aux_sym_81 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w aux_sym_7635 / x w i0) - φ (x p aux_sym_7635 / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (aux_sym_5656.trans_le a).trans (aux_sym_81 (fun w (z : (univ : Set T)) => aux_sym_176 (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : aux_sym_332 k' x univ ≤ finrank Q (aux_sym_6047 k' x) := by
    have a := aux_sym_81 (fun w z => aux_sym_176 k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have aux_sym_1252 := (aux_sym_10299 k').1
  refine fin aux_sym_9724 (aux_sym_1252.trans_le r2) (by omega) ((r1.trans ((aux_sym_10299 _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) aux_sym_2847).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ h_step_29621) R)))).trans_lt hN) aux_sym_5952 s0 aux_sym_8426 hA le_rfl (aux_sym_10448 z (fun q => (aux_sym_7331 q).1.1.1) d1) (aux_sym_10448 z' (fun q => (aux_sym_7331 q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
