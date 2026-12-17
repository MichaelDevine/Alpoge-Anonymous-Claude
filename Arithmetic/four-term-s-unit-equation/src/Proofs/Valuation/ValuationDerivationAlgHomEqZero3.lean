import Proofs.Valuation.ValuationDerivationAlgHom4
import Proofs.Valuation.ValuationDerivationFinsetLe3

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem aux_sym_8994 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]
section
variable (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem aux_sym_7842 (hY : aux_sym_9748 Y = 0) (h : S.w d g ≤ Y) : S.aux_sym_6643 g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have aux_sym_3415 : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [aux_sym_2097 (by simpa) aux_sym_3415] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.aux_sym_4058]⟩
theorem aux_lem_1161 (hY : aux_sym_9748 Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.aux_sym_6643 g := by
  rcases eq_or_ne Y 0 with rfl | aux_sym_3415
  · exact zero_le'
  have n : g ≠ 0 := fun z => aux_sym_3415 (by simpa [z] using h)
  rw [aux_sym_2097 aux_sym_3415 (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.aux_sym_4058]⟩
theorem aux_lt_lem_1175 (hY : aux_sym_9748 Y = 0) (h : S.aux_sym_6643 g < Y) : S.w d g < Y := lt_of_not_ge fun z => h.not_ge (aux_lem_1161 S d hY z)
theorem aux_le_lem_487 (hY : aux_sym_9748 Y = 0) (h : S.aux_sym_6643 g ≤ Y) (h' : 0 ≤ aux_sym_9748 (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (aux_lt_lem_1175 S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (aux_sym_2097 (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.aux_sym_4058]⟩)
theorem aux_sym_158 (h : aux_sym_9748 (S.w d g) = 0) : S.w d g = S.aux_sym_6643 g := le_antisymm (aux_lem_1161 S d h le_rfl) (aux_sym_7842 S d h le_rfl)
theorem alg_hom_eq_lem_27 (c : K) : S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := aux_sym_158 S d (S.const d c)
theorem aux_sym_3679 {h : F} (a : S.aux_sym_6643 (h - g) < S.aux_sym_6643 g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (aux_sym_348.aux_lt_lem_159 S d a)
theorem aux_lem_31467 (h : ∀ d, 0 ≤ aux_sym_9748 (S.w d g)) : aux_sym_9748 (S.w d g) = 0 := eq_zero_of_sum_lem_4 (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : aux_sym_9748 Y = 0) (h1 : ∀ d', S.aux_sym_6643 (f d' - f d) < S.aux_sym_6643 (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.aux_sym_6643 (f d) = Y := (aux_sym_158 S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [aux_sym_3679 S d' (h1 d'), aux_sym_158 S d' (aux_lem_31467 S d' fun c => ?_), e]
  have := h2 c
  rw [aux_sym_3679 S c (h1 c), ← e, aux_sym_2097 (by simpa) (by simpa), S.size, S.aux_sym_4058] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem aux_lem_32320 : aux_sym_49 2 S.aux_sym_6643 (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (aux_sym_348.aux_le_lem_8242 S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using aux_sym_348.aux_le_lem_8242 S d (h := (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using aux_sym_348.aux_le_lem_8242 S d (h := (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem aux_lem_13824 {q : F → F} (h : AuxStruct248 (S.w d) (S.δ d) q) : AuxStruct248 S.aux_sym_6643 (S.δ d) q where
  bound g := (aux_sym_348.aux_le_lem_8242 S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (aux_sym_348.aux_le_lem_8242 S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact aux_sym_348.aux_le_lem_8242 S d this
theorem aux_le_lem_628 (d' : S.Dir) : ∃ φ, ∀ g, S.aux_sym_6643 (S.δ d' g - S.δ d g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.aux_sym_6643.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.aux_sym_6643 (by ring)).trans_le this
end
theorem lt_of_valuation_lem_139 (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)
abbrev aux_sym_10287 : Type := Σ x, (C.S x).Dir
abbrev W (e : aux_sym_10287 C) : Valuation F Γ := (C.S e.1).w e.2
abbrev aux_decl_102 (e : aux_sym_10287 C) : F → F := (C.S e.1).δ e.2
abbrev aux_sym_2464 (e : aux_sym_10287 C) : Set F := T (aux_decl_102 C e) (C.q e.1 e.2)
theorem aux_eq_lem_13588 {e e' : aux_sym_10287 C} (he : C.Edge e e') {g : F} (hg : g ∈ aux_sym_2464 C e) (h : aux_sym_9748 (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact aux_eq_lem_1849 (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem aux_iff_lem_1213 {e e' : aux_sym_10287 C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : x / y ∈ aux_sym_2464 C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem aux_eq_lem_10160 (c : K) (h : ∀ e, algebraMap K F c ∈ aux_sym_2464 C e) (x y : C.V) :
    (C.S y).aux_sym_6643 (algebraMap K F c) = (C.S x).aux_sym_6643 (algebraMap K F c) :=
  C.aux_sym_10485 (fun y => (C.S y).aux_sym_6643 (algebraMap K F c) = (C.S x).aux_sym_6643 (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← alg_hom_eq_lem_27 _ e.2, ← alg_hom_eq_lem_27 _ e'.2]; exact aux_eq_lem_13588 C he (h e) ((C.S e.1).const _ _)) rfl y
theorem aux_sym_4932 (f : aux_sym_10287 C → F) {Y : Γ} (aux_sym_3415 : Y ≠ 0) (hY : aux_sym_9748 Y = 0) (hT : ∀ e, f e = 0 ∨ f e ∈ aux_sym_2464 C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).aux_sym_6643 (f ⟨x, d⟩) → (C.S x).aux_sym_6643 (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).aux_sym_6643 (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ aux_sym_9748 (W C e (f e)) = 0 := by
  have key : ∀ e : aux_sym_10287 C, f e ≠ 0 → (Y < (C.S e.1).aux_sym_6643 (f e) ↔ aux_sym_6360 Y < aux_sym_6360 (W C e (f e))) := fun e n => by
    rw [aux_sym_6745 aux_sym_3415 (by simpa), (C.S e.1).size, hY, (C.S e.1).aux_sym_4058]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      aux_sym_6360 (W C e' (f e')) = aux_sym_6360 (W C e (f e)) - l * aux_sym_9748 (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.aux_lem_9355 he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : aux_sym_10287 C, Y < (C.S e.1).aux_sym_6643 (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, aux_sym_10725, aux_sym_5944⟩ := C.max (fun e => W C e (f e)) (fun r => aux_sym_6360 Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => aux_sym_3679 (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg aux_sym_6360 (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg aux_sym_9748 (c d')).trans (aux_lem_31467 _ _ fun d'' => (z d'').trans_eq (congrArg aux_sym_9748 (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg aux_sym_9748 (aux_sym_5944 e)).trans aux_sym_10725⟩
    exact (lt_of_not_ge fun z => h.not_ge (aux_sym_7842 _ _ hY z)).trans_eq ((aux_sym_5944 e0).trans (aux_sym_5944 e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ aux_sym_9748 (W C e (f e)) := fun c => z.not_ge (aux_le_lem_487 _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, aux_sym_7933, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have aux_sym_8407 : aux_sym_6360 Y ≤ aux_sym_6360 (W C e (f e)) := ((aux_sym_6745 aux_sym_3415 n).1 z).elim le_of_lt fun c => c.1.le
    have aux_sym_6691 : ((aux_sym_9748 (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure aux_sym_2191 (aux_sym_2926 : C.V → Prop) (A : aux_sym_10287 C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ aux_sym_2926 x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : aux_sym_10287 C, aux_sym_2926 e.1
variable {C} {aux_sym_2926 : C.V → Prop} {A : aux_sym_10287 C → Prop} (R : aux_sym_2191 C aux_sym_2926 A) (f : (F → F) → F) {Y : Γ} (aux_sym_3415 : Y ≠ 0)
  (hY : aux_sym_9748 Y = 0) (hT : ∀ e, f (aux_decl_102 C e) ∈ aux_sym_2464 C e)
include R hY hT
include aux_sym_3415 in
theorem aux_sym_2191.le (hC : ∀ x, ¬ aux_sym_2926 x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).aux_sym_6643 (f ((C.S x).δ d)) →
      (C.S x).aux_sym_6643 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).aux_sym_6643 (f ((C.S x).δ d)))
    (hB : ∀ e : aux_sym_10287 C, aux_sym_2926 e.1 → A e → (C.S e.1).aux_sym_6643 (f (aux_decl_102 C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e (f (aux_decl_102 C e)))) (e : aux_sym_10287 C) (h : A e) :
    W C e (f (aux_decl_102 C e)) ≤ Y := by
  have b : ∀ e : aux_sym_10287 C, aux_sym_2926 e.1 → (C.S e.1).aux_sym_6643 (if A e then f (aux_decl_102 C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases aux_sym_4932 C (fun e => if A e then f (aux_decl_102 C e) else 0) aux_sym_3415 hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ aux_sym_2926 x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, aux_sym_8994]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((aux_sym_158 _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem aux_sym_2191.top (hC : ∀ x, ¬ aux_sym_2926 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).aux_sym_6643 (f ((C.S x).δ d)) →
      (C.S x).aux_sym_6643 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).aux_sym_6643 (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (aux_decl_102 C e)) ≤ Y) : aux_sym_2191 C aux_sym_2926 fun e => A e ∧ W C e (f (aux_decl_102 C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((aux_eq_lem_13588 C he (hT e) ((congrArg aux_sym_9748 a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (aux_lem_1161 _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem aux_sym_2191.aux_sym_8492 {e : aux_sym_10287 C} (h : A e) : ∃ e', aux_sym_2926 e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ aux_sym_2926 e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.aux_sym_10485 (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end aux_sym_5167.AuxNs1603
