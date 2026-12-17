import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.NumberField.NumberFieldPlaceMvpoly96

open scoped BigOperators
open Classical
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs2294
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : AuxNs6374) (hr : 2 ≤ r)

def aux_sym_205 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : aux_sym_371 r :=
  (hcc r (aux_sym_5624 a b v) (auxDef_8222 v) (top a b v) hr).choose

def aux_sym_5721 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (aux_sym_5624 a b v) (auxDef_8222 v) (top a b v) hr).choose_spec.choose

theorem aux_lem_20090 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (aux_sym_205 hcc hr a b v).aux_sym_288 = top a b v ∧ AuxNs1035 (aux_sym_205 hcc hr a b v) (aux_sym_5624 a b v) (auxDef_8222 v) (aux_sym_5721 hcc hr a b v) ∧
      r * aux_sym_7170 (aux_sym_205 hcc hr a b v) (aux_sym_5624 a b v) (auxDef_8222 v) (aux_sym_5721 hcc hr a b v) ≤
        r * min (aux_sym_5624 a b v) 1 + (r + 2) * auxDef_8222 v + aux_sym_5624 a b v :=
  (hcc r (aux_sym_5624 a b v) (auxDef_8222 v) (top a b v) hr).choose_spec.choose_spec

def auxDef_576 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  aux_sym_7170 (aux_sym_205 hcc hr a b v) (aux_sym_5624 a b v) (auxDef_8222 v) (aux_sym_5721 hcc hr a b v)

def aux_sym_8606 (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : aux_sym_371 r) (t : Fin 5 → 𝓞 F) : Prop :=
  AuxNs5708 f θ a b t ∧
  (∀ v ∈ S, aux_sym_205 hcc hr a b v = f →
    f.AuxStruct289 (aevalDef_31 f a b t v) (aevalDef_31 f a b t v 0 + aevalDef_31 f a b t v 1 - auxDef_576 hcc hr a b v) ∧
    ∑ s, aevalDef_31 f a b t v s ≤ 6 * aux_sym_61 v (a * b * (a + b)) + 3 * auxDef_576 hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.AuxStruct289 (placeLogAevalDef f θ a b t v)
      (placeLogAevalDef f θ a b t v 0 + placeLogAevalDef f θ a b t v 1 - (placeLogAevalDef f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, placeLogAevalDef f θ a b t v s ≤ 3 * placeLogAevalDef f θ a b t v 0 + 20 * r

theorem aux_sym_3478 (hfin : numberFieldFinsetDef_6) (hinf : AuxNs1942) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : AuxNs311 x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : aux_sym_371 r) : ∃ t, aux_sym_8606 hcc hr θ a b S f t := by
  rcases f with aux_sym_1305 | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl aux_sym_1305) (S.filter fun v => aux_sym_205 hcc hr a b v = .inl aux_sym_1305) (aux_sym_5624 a b)
      (aux_sym_5721 hcc hr a b) hb (by simp) (by
        intro v aux_sym_6589
        obtain ⟨aux_sym_6589, hc⟩ := Finset.mem_filter.1 aux_sym_6589
        obtain ⟨hfr, h_step_17833, -⟩ := aux_lem_20090 hcc hr a b v
        rw [hc] at hfr h_step_17833
        refine ⟨(hS v).1 aux_sym_6589, ?_, h_step_17833⟩
        rw [hfr]
        exact aux_eq_lem_3611 a b v)
    refine ⟨t, hF, fun v aux_sym_6589 hc => ?_, fun v h => absurd h (by simp)⟩
    unfold auxDef_576
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨aux_sym_6589, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (aux_lem_20090 hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (aux_sym_7602 a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : AuxNs6374) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : aux_sym_371 r → Fin 5 → 𝓞 F)

def aux_sym_296 : AuxNs4792 r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem aeval_eq_of_mvpoly_lem_57 (f : aux_sym_371 r) {g : MvPolynomial (AuxNs4792 r) ℤ} (hg : rename (aux_sym_1139 f) g = g) :
    aeval (aux_sym_296 a b t) g = aeval (aux_decl_682 a b (t f)) g := by
  have : aux_decl_682 a b (t f) = aux_sym_296 a b t ∘ aux_sym_1139 f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem aux_ne_zero_lem_737 {f : aux_sym_371 r} (hF : AuxNs5708 f θ a b (t f)) : aeval (aux_decl_682 a b (t f)) f.aux_sym_303 ≠ 0 := by
  unfold aux_sym_371.aux_sym_303
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [aux_sym_371.aux_sym_282, aux_sym_371.aux_sym_303, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (aux_ne_zero_lem_5 f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem aux_sym_794 {f : aux_sym_371 r} (hF : AuxNs5708 f θ a b (t f)) : aeval (aux_sym_296 a b t) f.lead ≠ 0 := by
  rw [aeval_eq_of_mvpoly_lem_57 a b t f (aux_eq_lem_771 f)]
  simp only [aux_sym_371.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aux_ne_zero_lem_737 θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem aeval_le_lem_9 {f : aux_sym_371 r} (hF : AuxNs5708 f θ a b (t f)) (hθ : 0 ≤ θ) :
    aux_sym_2211 (aeval (aux_sym_296 a b t) f.lead) ≤ f.auxDef_488 * θ := by
  rw [aeval_eq_of_mvpoly_lem_57 a b t f (aux_eq_lem_771 f)]
  simp only [aux_sym_371.lead, map_mul, map_pow]
  have hu : aux_sym_2211 (aeval (aux_decl_682 a b (t f)) f.aux_sym_303) ≤ (if f.shift then 7 else 0) * θ := by
    unfold aux_sym_371.aux_sym_303
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.aux_sym_257 3 = 7 := by rcases f with f | f <;> rfl
      simpa [aux_sym_371.aux_sym_2394, aux_decl_682, h7] using this
    · simp [aux_lem_30658]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := aux_lem_4545 (aeval (aux_decl_682 a b (t f)) f.aux_sym_303 ^ 2 * aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 2) ^ f.e)
    (aeval (aux_decl_682 a b (t f)) f.top ^ (f.e - 1))
  have h2 := aux_lem_4545 (aeval (aux_decl_682 a b (t f)) f.aux_sym_303 ^ 2) (aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 2) ^ f.e)
  have h3 := aux_lem_26450 (aeval (aux_decl_682 a b (t f)) f.aux_sym_303) 2
  have h4 := aux_lem_26450 (aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 2)) f.e
  have h5 := aux_lem_26450 (aeval (aux_decl_682 a b (t f)) f.top) (f.e - 1)
  have aux_sym_6595 : f.aux_sym_198 5 = f.aux_sym_2394 2 := rfl
  have e2 : f.aux_sym_198 2 = f.top := rfl
  have h_step_39768 : f.auxDef_5871 5 = f.aux_sym_257 2 := rfl
  rw [aux_sym_6595, h_step_39768] at hn
  rw [e2] at hL
  have h_step_45958 : (f.auxDef_488 : ℝ) = (if f.shift then 14 else 0) + f.e * f.aux_sym_257 2 + ((f.e - 1 : ℕ) : ℝ) * f.auxDef_5871 2 := by
    unfold aux_sym_371.auxDef_488; split_ifs <;> push_cast <;> ring
  rw [h_step_45958]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * aux_sym_2211 (aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 2)) ≤ f.e * (f.aux_sym_257 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * aux_sym_2211 (aeval (aux_decl_682 a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.auxDef_5871 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev aux_sym_9762 : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def aux_sym_4989 (f : aux_sym_371 r) : aux_sym_9762 F → Fin 6 → ℝ := Sum.elim (aevalDef_31 f a b (t f)) (placeLogAevalDef f θ a b (t f))

def aux_sym_5421 (f : aux_sym_371 r) : aux_sym_9762 F → ℝ
  | .inl v => aux_sym_4989 θ a b t f (.inl v) 0 + aux_sym_4989 θ a b t f (.inl v) 1 - auxDef_576 hcc hr a b v
  | .inr v => aux_sym_4989 θ a b t f (.inr v) 0 + aux_sym_4989 θ a b t f (.inr v) 1 - (aux_sym_4989 θ a b t f (.inr v) 0 / r + 6 * r)

def auxDef_3138 (f : aux_sym_371 r) : aux_sym_9762 F → Prop
  | .inl v => v ∈ S ∧ aux_sym_205 hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def aux_sym_3921 (f : aux_sym_371 r) (w : aux_sym_9762 F) : ℝ :=
  aux_decl_196 r * (f.auxDef_10798 (aux_sym_4989 θ a b t f w) + aux_sym_5421 hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * aux_decl_196 r)) * aux_sym_4989 θ a b t f w 1) - ∑ s, aux_sym_4989 θ a b t f w s

def use (f : aux_sym_371 r) : Finset (Fin 6 → Fin (aux_decl_196 r * auxDef_11620 r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, auxDef_3138 hcc hr a b S f w → aux_sym_3921 hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * aux_sym_4989 θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈aux_sym_3921 hcc hr θ a b t (aux_sym_205 hcc hr a b v) (.inl v)⌉₊

def aux_decl_754 (v : InfinitePlace F) : ℝ :=
  aux_sym_3921 hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    aux_decl_196 r * aux_sym_371.auxDef_10798 (Sum.inr (low a b v) : aux_sym_371 r) (aux_sym_4989 θ a b t (.inr (low a b v)) (.inr v))

theorem aeval_eq_lem_157 (f : aux_sym_371 r) : aeval (aux_decl_682 a b (t f)) f.aux_decl_90 = ![a, b, a + b] f.aux_sym_288 := by
  unfold aux_sym_371.aux_decl_90; generalize f.aux_sym_288 = j; fin_cases j <;> simp [aux_decl_682]

theorem aeval_eq_lem_113 (f : aux_sym_371 r) : aeval (aux_decl_682 a b (t f)) f.snd = ![b, a, a] f.aux_sym_288 := by
  unfold aux_sym_371.snd; generalize f.aux_sym_288 = j; fin_cases j <;> simp [aux_decl_682]

theorem aux_eq_zero_lem_1437 {f : aux_sym_371 r} (hF : AuxNs5708 f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.AuxStruct289 (aevalDef_31 f a b (t f) v) G) : aux_sym_61 v (aeval (aux_decl_682 a b (t f)) f.aux_sym_303) = 0 := by
  have hu := aux_ne_zero_lem_737 θ a b t hF
  unfold aux_sym_371.aux_sym_303 at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have aux_sym_8036 : ∀ s, aeval (aux_decl_682 a b (t f)) (f.aux_sym_198 s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [aux_sym_371.aux_sym_282, aux_sym_371.aux_sym_303, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 2) ≠ 0 := aux_sym_8036 5
    have h2 : aeval (aux_decl_682 a b (t f)) f.top ≠ 0 := aux_sym_8036 2
    have h3 : aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 0) ≠ 0 := aux_sym_8036 3
    have h4 : aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 1) ≠ 0 := aux_sym_8036 4
    have h1 : aeval (aux_decl_682 a b (t f)) f.snd ≠ 0 := aux_sym_8036 1
    have := congrArg (aux_sym_61 v) hrel
    rw [aux_lem_108 v (mul_ne_zero h5 h2), aux_lem_136 v h5 h2,
      aux_lem_136 v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), aux_lem_108 v h3,
      aux_lem_108 v (mul_ne_zero h4 (mul_ne_zero hu h1)), aux_lem_136 v h4 (mul_ne_zero hu h1), aux_lem_136 v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * aux_sym_61 v (aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [aevalDef_31] at hr
      have aux_sym_6595 : f.aux_sym_198 5 = f.aux_sym_2394 2 := rfl
      have e2 : f.aux_sym_198 2 = f.top := rfl
      have aux_sym_7858 : f.aux_sym_198 3 = f.aux_sym_2394 0 := rfl
      have aux_sym_755 : f.aux_sym_198 4 = f.aux_sym_2394 1 := rfl
      have e1 : f.aux_sym_198 1 = f.snd := rfl
      rw [aux_sym_6595, e2, aux_sym_7858, aux_sym_755, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_5 f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [aux_lem_603]

theorem aeval_eq_lem_74 {f : aux_sym_371 r} (hF : AuxNs5708 f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.AuxStruct289 (aevalDef_31 f a b (t f) v) G) :
    (aux_sym_61 v (aeval (aux_sym_296 a b t) (f.lead ^ aux_decl_196 r)) : ℝ) = aux_decl_196 r * f.auxDef_10798 (aevalDef_31 f a b (t f) v) := by
  have hu := aux_ne_zero_lem_737 θ a b t hF
  have h5 : aeval (aux_decl_682 a b (t f)) (f.aux_sym_2394 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (aux_decl_682 a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, aeval_eq_of_mvpoly_lem_57 a b t f (aux_eq_lem_771 f)]
  simp only [aux_sym_371.lead, map_mul, map_pow]
  rw [aux_lem_108 v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    aux_lem_136 v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    aux_lem_136 v (pow_ne_zero _ hu) (pow_ne_zero _ h5), aux_lem_108 v hu, aux_lem_108 v h5, aux_lem_108 v h2,
    aux_eq_zero_lem_1437 θ a b t hF v hG]
  simp only [aux_sym_371.auxDef_10798, aevalDef_31]
  have aux_sym_6595 : f.aux_sym_198 5 = f.aux_sym_2394 2 := rfl
  have e2 : f.aux_sym_198 2 = f.top := rfl
  rw [aux_sym_6595, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (aux_ne_zero_lem_5 f))]
  ring

theorem aeval_le_lem_6 (ht : ∀ f, aux_sym_8606 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (aux_sym_6589 : v ∈ S) :
    aux_decl_196 r * aux_sym_5624 a b v + (5 * aux_decl_196 r / 2 - 1 / 2) * aux_sym_61 v (![b, a, a] (top a b v)) -
      (aux_decl_196 r + 3) * auxDef_576 hcc hr a b v - 6 * aux_sym_61 v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - aux_sym_61 v (aeval (aux_sym_296 a b t) ((aux_sym_205 hcc hr a b v).lead ^ aux_decl_196 r)) := by
  have hfr := (aux_lem_20090 hcc hr a b v).1
  have aux_sym_10764 : aux_sym_3921 hcc hr θ a b t (aux_sym_205 hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : aux_sym_205 hcc hr a b v = f at hfr aux_sym_10764 ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v aux_sym_6589 hf
  rw [aeval_eq_lem_74 θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < aux_decl_196 r := by exact_mod_cast aux_lt_lem_28 r (by omega)
  have h0 : aevalDef_31 f a b (t f) v 0 = aux_sym_61 v (![b, a, a] (top a b v)) + aux_sym_5624 a b v := by
    show (aux_sym_61 v (aeval (aux_decl_682 a b (t f)) f.aux_decl_90) : ℝ) = _
    rw [aeval_eq_lem_157, hfr, aux_eq_lem_3611]; push_cast; ring
  have h1 : aevalDef_31 f a b (t f) v 1 = aux_sym_61 v (![b, a, a] (top a b v)) := by
    show (aux_sym_61 v (aeval (aux_decl_682 a b (t f)) f.snd) : ℝ) = _
    rw [aeval_eq_lem_113, hfr]
  have hg : aux_sym_5421 hcc hr θ a b t f (.inl v) = aevalDef_31 f a b (t f) v 0 + aevalDef_31 f a b (t f) v 1 -
      auxDef_576 hcc hr a b v := rfl
  have hn : aux_sym_3921 hcc hr θ a b t f (.inl v) = aux_decl_196 r * (f.auxDef_10798 (aevalDef_31 f a b (t f) v) +
      aux_sym_5421 hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * aux_decl_196 r)) * aevalDef_31 f a b (t f) v 1) -
      ∑ s, aevalDef_31 f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at aux_sym_10764
  have e : (aux_decl_196 r : ℝ) * (1 / (2 * aux_decl_196 r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, aux_sym_10764]

theorem aux_le_lem_5938 (hr1 : 1 ≤ r) (f : aux_sym_371 r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [aux_sym_371.e, Sum.elim_inl]; exact i.isLt
  · simp only [aux_sym_371.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem aux_le_lem_5707 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (aux_sym_6589 : x ∈ v.asIdeal) : 1 ≤ aux_sym_61 v x := by
  unfold aux_sym_61
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact aux_sym_6589

theorem aux_le_lem_78 (ht : ∀ f, aux_sym_8606 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (aux_sym_6589 : v ∈ S)
    (hN : 1 ≤ aux_sym_61 v (a * b * (a + b))) (hex : aux_sym_5624 a b v ≤ aux_sym_61 v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * aux_decl_196 r * (r ^ 2 + 2) * ((aux_sym_61 v (a * b * (a + b)) : ℝ) + auxDef_8222 v) := by
  have hN1 : (1 : ℝ) ≤ aux_sym_61 v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (auxDef_576 hcc hr a b v : ℝ) ≤ 3 * aux_sym_61 v (a * b * (a + b)) + 2 * auxDef_8222 v := by
    have h1 : (r : ℝ) * auxDef_576 hcc hr a b v ≤ r * ((min (aux_sym_5624 a b v) 1 : ℕ) : ℝ) + (r + 2) * auxDef_8222 v + aux_sym_5624 a b v := by
      exact_mod_cast (aux_lem_20090 hcc hr a b v).2.2
    have aux_sym_2099 : ((min (aux_sym_5624 a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (aux_sym_5624 a b v : ℝ) ≤ aux_sym_61 v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ auxDef_8222 v := by positivity
    have aux_sym_5336 : (r : ℝ) * ((min (aux_sym_5624 a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have aux_sym_5555 : (r + 2 : ℝ) * auxDef_8222 v ≤ 2 * r * auxDef_8222 v := by nlinarith
    have aux_sym_3657 : (aux_sym_5624 a b v : ℝ) ≤ r * aux_sym_61 v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (aux_lem_20090 hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (aux_sym_3921 hcc hr θ a b t (aux_sym_205 hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (aux_sym_3921 hcc hr θ a b t (aux_sym_205 hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (aux_sym_3921 hcc hr θ a b t (aux_sym_205 hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, aux_sym_205 hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v aux_sym_6589 hf
  have hn : aux_sym_3921 hcc hr θ a b t f (.inl v) = aux_decl_196 r * (f.auxDef_10798 (aevalDef_31 f a b (t f) v) +
      (aevalDef_31 f a b (t f) v 0 + aevalDef_31 f a b (t f) v 1 - auxDef_576 hcc hr a b v) +
      (1 / 2 - 1 / (2 * aux_decl_196 r)) * aevalDef_31 f a b (t f) v 1) - ∑ s, aevalDef_31 f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ aux_decl_196 r := by
    have h1 : 1 ≤ r := by omega
    have := aux_lt_lem_28 r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast aux_le_lem_5938 h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (aux_ne_zero_lem_5 f)
  have h_step_52984 := Fin.sum_univ_six (aevalDef_31 f a b (t f) v)
  have h_step_14704 : (0 : ℝ) ≤ auxDef_576 hcc hr a b v := by positivity
  have hlo : f.auxDef_10798 (aevalDef_31 f a b (t f) v) ≤ r ^ 2 * ∑ s, aevalDef_31 f a b (t f) v s := by
    unfold aux_sym_371.auxDef_10798
    rw [h_step_52984]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * aux_decl_196 r) := by positivity
  have aux_sym_7472 : f.auxDef_10798 (aevalDef_31 f a b (t f) v) +
      (aevalDef_31 f a b (t f) v 0 + aevalDef_31 f a b (t f) v 1 - auxDef_576 hcc hr a b v) +
      (1 / 2 - 1 / (2 * aux_decl_196 r)) * aevalDef_31 f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, aevalDef_31 f a b (t f) v s := by
    rw [h_step_52984] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have h_step_7331 : ∑ s, aevalDef_31 f a b (t f) v s ≤ 15 * aux_sym_61 v (a * b * (a + b)) + 6 * auxDef_8222 v := by
    linarith
  have h_step_10787 : 0 ≤ ∑ s, aevalDef_31 f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ aux_decl_196 r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ auxDef_8222 v := by positivity
  have aux_sym_5336 : (aux_decl_196 r : ℝ) * (f.auxDef_10798 (aevalDef_31 f a b (t f) v) +
      (aevalDef_31 f a b (t f) v 0 + aevalDef_31 f a b (t f) v 1 - auxDef_576 hcc hr a b v) +
      (1 / 2 - 1 / (2 * aux_decl_196 r)) * aevalDef_31 f a b (t f) v 1) ≤ aux_decl_196 r * ((r ^ 2 + 2) * ∑ s, aevalDef_31 f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left aux_sym_7472 (by linarith)
  have aux_sym_5555 : (aux_decl_196 r : ℝ) * ((r ^ 2 + 2) * ∑ s, aevalDef_31 f a b (t f) v s) ≤
      aux_decl_196 r * (r ^ 2 + 2) * (15 * aux_sym_61 v (a * b * (a + b)) + 6 * auxDef_8222 v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_7331 (by linarith)
  have aux_sym_3657 : (1 : ℝ) ≤ aux_decl_196 r * (r ^ 2 + 2) * aux_sym_61 v (a * b * (a + b)) := by nlinarith
  have aux_sym_9236 : (0 : ℝ) ≤ aux_decl_196 r * (r ^ 2 + 2) * auxDef_8222 v := by positivity
  have hmax : max (aux_decl_196 r * (f.auxDef_10798 (aevalDef_31 f a b (t f) v) +
      (aevalDef_31 f a b (t f) v 0 + aevalDef_31 f a b (t f) v 1 - auxDef_576 hcc hr a b v) +
      (1 / 2 - 1 / (2 * aux_decl_196 r)) * aevalDef_31 f a b (t f) v 1) - ∑ s, aevalDef_31 f a b (t f) v s) 0 ≤
      aux_decl_196 r * (r ^ 2 + 2) * (15 * aux_sym_61 v (a * b * (a + b)) + 6 * auxDef_8222 v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ aux_decl_196 r * (r ^ 2 + 2) * (15 * aux_sym_61 v (a * b * (a + b)) + 6 * auxDef_8222 v) + 1 := by
    linarith
  linarith

theorem log_le_of_place_lem_5 (ht : ∀ f, aux_sym_8606 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ aux_decl_754 hcc hr θ a b t v := by
  unfold aux_decl_754
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (aux_decl_196 r : ℝ) = 100000 * r := by unfold aux_decl_196; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_decl_90 (Sum.inr j : aux_sym_371 r)) : 𝓞 F) : F)) = _
    rw [aeval_eq_lem_157]; simp [aux_sym_371.aux_sym_288]
  have hlo : aux_sym_371.auxDef_10798 (Sum.inr j : aux_sym_371 r) (aux_sym_4989 θ a b t (.inr j) (.inr v)) = aux_sym_4989 θ a b t (.inr j) (.inr v) 5 := by
    simp [aux_sym_371.auxDef_10798, aux_sym_371.e]
  unfold aux_sym_3921
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ aux_decl_196 r * (placeLogAevalDef _ θ a b (t (.inr j)) v 5 +
    (placeLogAevalDef _ θ a b (t (.inr j)) v 0 + placeLogAevalDef _ θ a b (t (.inr j)) v 1 -
      (placeLogAevalDef _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * aux_decl_196 r)) * placeLogAevalDef _ θ a b (t (.inr j)) v 1) -
    ∑ s, placeLogAevalDef _ θ a b (t (.inr j)) v s - aux_decl_196 r * placeLogAevalDef _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have h_step_6791 := hG.nonneg 1
  have h_step_6475 := hG.nonneg 0
  have h_step_9666 : (aux_decl_196 r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have h_step_23729 : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (aux_decl_196 r : ℝ) * (1 / (2 * aux_decl_196 r)) = 1 / 2 := by field_simp
  have e2 : (aux_decl_196 r : ℝ) * (placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v 0 / r) =
      100000 * placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have h_step_54339 : 0 ≤ (aux_decl_196 r : ℝ) * placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at h_step_54339 e e2 ⊢
  nlinarith [e, e2, hsum, h_step_54339, h_step_6791, h_step_6475]

theorem log_le_of_place_lem_8 (ht : ∀ f, aux_sym_8606 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_decl_90 (Sum.inr j : aux_sym_371 r)) : 𝓞 F) : F)) = _
    rw [aeval_eq_lem_157]; simp [aux_sym_371.aux_sym_288]
  rw [h0] at hG; exact hG

theorem log_le_of_place_lem_17 (ht : ∀ f, aux_sym_8606 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |aux_decl_754 hcc hr θ a b t v| ≤ (8 * aux_decl_196 r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * aux_decl_196 r + 20) * r := by
  unfold aux_decl_754
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_decl_90 (Sum.inr j : aux_sym_371 r)) : 𝓞 F) : F)) = _
    rw [aeval_eq_lem_157]; simp [aux_sym_371.aux_sym_288]
  have hlo : aux_sym_371.auxDef_10798 (Sum.inr j : aux_sym_371 r) (aux_sym_4989 θ a b t (.inr j) (.inr v)) = aux_sym_4989 θ a b t (.inr j) (.inr v) 5 := by
    simp [aux_sym_371.auxDef_10798, aux_sym_371.e]
  unfold aux_sym_3921
  rw [hlo]
  show |aux_decl_196 r * (placeLogAevalDef _ θ a b (t (.inr j)) v 5 +
    (placeLogAevalDef _ θ a b (t (.inr j)) v 0 + placeLogAevalDef _ θ a b (t (.inr j)) v 1 -
      (placeLogAevalDef _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * aux_decl_196 r)) * placeLogAevalDef _ θ a b (t (.inr j)) v 1) -
    ∑ s, placeLogAevalDef _ θ a b (t (.inr j)) v s - aux_decl_196 r * placeLogAevalDef _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have h_step_52984 := Fin.sum_univ_six (placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ aux_decl_196 r := by
    have h1 : 1 ≤ r := by omega
    have := aux_lt_lem_28 r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := placeLogAevalDef (Sum.inr j : aux_sym_371 r) θ a b (t (.inr j)) v with h_step_16635
  have e2 : (aux_decl_196 r : ℝ) * ((1 / 2 - 1 / (2 * aux_decl_196 r)) * o 1) = aux_decl_196 r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (aux_decl_196 r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have h_step_41615 : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [h_step_52984] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (aux_decl_196 r : ℝ) * o 1 ≤ aux_decl_196 r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left h_step_41615 (by linarith)
  have aux_sym_838 : 0 ≤ (aux_decl_196 r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have aux_sym_2364 : 0 ≤ (aux_decl_196 r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have aux_sym_7726 : 0 ≤ (aux_decl_196 r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have aux_sym_8279 : 0 ≤ (aux_decl_196 r : ℝ) * r := by nlinarith
  have h_step_10787 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, hsum, h_step_10787, ho 0, ho 1]

theorem aux_lem_2899 (ht : ∀ f, aux_sym_8606 hcc hr θ a b S f (t f)) (f : aux_sym_371 r) (w : aux_sym_9762 F) (hw : auxDef_3138 hcc hr a b S f w) :
    f.AuxStruct289 (aux_sym_4989 θ a b t f w) (aux_sym_5421 hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end AuxNs2294

end aux_sym_5167.Flat.AuxNs21
