import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938

private lemma aux_lem_27466 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_lem_27466 h hb, he⟩

private lemma aux_lem_21153 {n : ℕ} {X : aux_sym_6047 n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.AuxNs564 g u) :
    X.AuxNs564 g' u :=
  ⟨fun l => aux_lem_3156 h (hu.1 l), hu.2⟩

private lemma aux_lem_27054 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.AuxNs4317 z e') : X.AuxNs4317 z e :=
  fun f hf => hz f (aux_lem_3156 h hf)

private lemma aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (aux_sym_5016 hG) h b

private lemma aux_sym_5597 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma eq_of_number_field_place_lem_11 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := aux_sym_5597 v k.factorial
  have h2 := aux_sym_5597 v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have h_step_51736 : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma aux_sym_3292.aux_lem_585 {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold aux_sym_3292.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_lem_1146 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {n : ℕ} (X : aux_sym_6047 n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, aux_sym_9536 g X.τ (u l)) :
    aux_sym_9536 (G^[4] g) X.τ (auxDef_13294 X.D u) := by
  obtain ⟨h_step_32240, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : AuxNs1828 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := aux_sym_5016 hG
  have h_step_1308 : ∀ a i, aux_sym_9536 (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have aux_sym_9871 : B.AuxStruct302 (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show aux_sym_9536 (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (h_step_32240 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (h_step_32240 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : aux_sym_9536 (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) aux_sym_9871 (aux_lem_3156 (hg g) (hu i))
    have h2 : aux_sym_9536 (G g) X.τ (u i)⁻¹ := (h_step_32240 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_step_32240 B (G (G g)) _ _ h1 (aux_lem_3156 (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard h_step_1308

theorem aux_lem_31839 : auxDef_3801 := by
  intro hPL G G' hL hS hV hI hA h_step_2522 s n m X b F E _ _ _ _ z v hO hm hz aux_sym_6589 hb
  have hG := hL.1
  have aux_sym_6565 : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (aux_le_lem_5421 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.AuxNs4317 z (G^[k] s) := fun k hk => aux_lem_27054 (aux_sym_6565 k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => eq_of_number_field_place_lem_11 v (aux_sym_6565 k hk) aux_sym_6589
  obtain ⟨u₁, c₁, hu₁, h_step_44515, h_step_49023, hineq⟩ := h_step_2522 s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases h_step_49023 with ⟨rfl, hunit⟩ | h_step_47666
  swap
  · exact ⟨u₁, c₁, aux_lem_21153 (aux_sym_6565 1 (by norm_num)) hu₁, Or.inr h_step_47666, hineq⟩
  by_cases aux_sym_3246 : ∀ x, aux_sym_9536 (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, aux_lem_21153 (aux_sym_6565 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) aux_sym_3246⟩, hineq⟩
  push Not at aux_sym_3246
  obtain ⟨x, hx, hx1⟩ := aux_sym_3246
  have hs : s ≤ G s := aux_sym_5016 hG s
  have h_step_54980 : AuxNs4866 (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, h_step_17556, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => aux_lem_3156 hs (hw l), h_step_17556⟩
  obtain ⟨u', c, hu', h_step_41900, h_step_32676, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x h_step_54980 (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (aux_le_lem_5421 hG (by norm_num : 0 ≤ 2) s)
  have h_step_40115 : aux_sym_9536 (G^[6] s) X.τ (auxDef_13294 X.D u') := by
    have := aux_lem_1146 hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have h_step_52139 : n ≤ G^[6] s := hn₂.trans (aux_le_lem_5421 hG (by norm_num) s)
  have h_step_8151 : aux_sym_9536 (G^[6] s) X.τ c := aux_lem_3156 (aux_le_lem_5421 hG (by norm_num : 2 ≤ 6) s) h_step_32676
  obtain ⟨-, aux_sym_8036, h_step_38448⟩ := hV (G^[6] s) n X E z h_step_52139 (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have aux_sym_1439 : z.val c ≠ 0 := (aux_sym_8036 c hc0 h_step_8151).1
  have hzw : z.val (auxDef_13294 X.D u') ≠ 0 := (aux_sym_8036 _ hu'.2 h_step_40115).1
  have hmul : z.val (auxDef_13294 X.D u₁) = z.val c * z.val (auxDef_13294 X.D u') := by
    rw [hvol]
    exact z.aux_lem_585 (hgen 6 (by norm_num) c h_step_8151) (hgen 6 (by norm_num) _ h_step_40115)
  have aux_sym_446 : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (h_step_38448 (Fin n) u₁ fun l => aux_lem_3156 (aux_le_lem_5421 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using h_step_52139) c h_step_41900 h_step_8151
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) aux_sym_446
  obtain ⟨a, ha⟩ := h_step_44515 _ hcF
  have h_step_21948 : 0 ≤ aux_sym_9762.aux_sym_4393 (.inr v : aux_sym_9762 E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have h_step_26064 : aux_sym_9762.normDef_23 (.inr v : aux_sym_9762 E) (z.val ∘ u') ≤ aux_sym_9762.aux_sym_4393 (.inr v : aux_sym_9762 E) := by
    unfold aux_sym_9762.normDef_23
    split_ifs
    · exact le_rfl
    · exact h_step_21948
  have hch₁ : aux_sym_9762.normDef_23 (.inr v : aux_sym_9762 E) (z.val ∘ u₁) = 0 := by
    unfold aux_sym_9762.normDef_23
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + aux_sym_9762.normDef_23 (.inr v : aux_sym_9762 E) (z.val ∘ u'),
    aux_lem_21153 (aux_sym_6565 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact aux_sym_1439 ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have aux_sym_9897 : X.normLogDef z (.inr v) u₁ =
        X.normLogDef z (.inr v) u' + (log (v (z.val c)) + aux_sym_9762.normDef_23 (.inr v : aux_sym_9762 E) (z.val ∘ u')) := by
      simp only [aux_sym_6047.normLogDef, hch₁, aux_sym_9762.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 aux_sym_1439) ((map_ne_zero v).2 hzw)]
      ring
    rw [← aux_sym_9897]
    simpa using hineq

end aux_sym_5167.aux_sym_7962.Cone
