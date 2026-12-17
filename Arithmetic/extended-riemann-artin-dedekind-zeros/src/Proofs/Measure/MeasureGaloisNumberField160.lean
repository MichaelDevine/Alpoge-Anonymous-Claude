module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.ZMod.ZmodFinsetFinsuppEq2


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4931
open aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_194 (a q : ℕ) {b : ℕ} (e : aux_sym_8728 D a) (h : aux_sym_8728 D b) : aux_sym_8728 D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def auxDef_4519 (q : ℕ) {s : ℕ} (w : aux_sym_8728 D s) : aux_sym_8728 D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem aux_lt_lem_620 {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem aux_eq_lem_13554 {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : aux_sym_8728 D a) (h : aux_sym_8728 D b) (k : D) :
    (zmodDef_194 (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold zmodDef_194
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact aux_lt_lem_620 (ZMod.val_lt _) (ZMod.val_lt _)

theorem aux_injective_lem_294 {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : aux_sym_8728 D a × aux_sym_8728 D b => zmodDef_194 (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ h_step_12015
  have aux_sym_6589 : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← aux_eq_lem_13554 hab, ← aux_eq_lem_13554 hab]
    exact congrArg (fun f => (f k).val) h_step_12015
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (aux_sym_6589 k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (aux_sym_6589 k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def zmodCardDef {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : aux_sym_8728 D a × aux_sym_8728 D b ≃ aux_sym_8728 D q :=
  Equiv.ofBijective (fun p => zmodDef_194 a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨aux_injective_lem_294 hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem aux_eq_lem_1342 (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : aux_sym_8728 D a) (h : aux_sym_8728 D b) : aux_sym_9833.Field.aux_sym_1850 bs (zmodDef_194 a q e h) = aux_sym_9833.Field.aux_sym_1850 bs e + (a : O) * aux_sym_9833.Field.aux_sym_1850 bs h := by
  simp only [aux_sym_9833.Field.aux_sym_1850, aux_eq_lem_13554 hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def auxDef_1784 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (d : aux_sym_8728 D q) (w : aux_sym_8728 D s) : aux_sym_8728 D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom aux_sym_10975 (ZMod a) (w k)

theorem zmod_eq_lem_190 {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def aux_decl_182 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) :
    (aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b) →+ (aux_sym_8728 D a × aux_sym_8728 D b × aux_sym_8728 D b × (Unit → aux_sym_8728 D q)) :=
  AddMonoidHom.mk' (fun x => (auxDef_1784 haq aux_sym_10975 x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [auxDef_1784, map_add] <;> abel)

theorem aux_surjective_lem_69 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) : Function.Surjective (aux_decl_182 (D := D) (b := b) haq aux_sym_10975) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective aux_sym_10975 (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (auxDef_1784 haq aux_sym_10975 (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [auxDef_1784]
  rw [Classical.choose_spec (ZMod.castHom_surjective aux_sym_10975 (e k - ZMod.castHom haq _ (d () k)))]
  abel

def aux_decl_330 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (π : aux_sym_8728 D b × aux_sym_8728 D b →+ aux_sym_8728 D b) :
    (aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b) →+ (aux_sym_8728 D s × aux_sym_8728 D a × aux_sym_8728 D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, auxDef_1784 haq aux_sym_10975 x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [auxDef_1784, map_add] <;> abel)

theorem aux_surjective_lem_25 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (π : aux_sym_8728 D b × aux_sym_8728 D b →+ aux_sym_8728 D b)
    (hπ : Function.Surjective π) : Function.Surjective (aux_decl_330 (D := D) haq aux_sym_10975 π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom aux_sym_10975 _ (w k))), w, hh), ?_⟩
  show (w, auxDef_1784 haq aux_sym_10975 _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [auxDef_1784]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom aux_sym_10975 _ (w k)))]
  abel

def aux_sym_2616 : (aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b) →+ (aux_sym_8728 D s × aux_sym_8728 D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem aux_surjective_lem_20 : Function.Surjective (aux_sym_2616 (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def aux_sym_8600 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (U : aux_sym_1797 → aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b) : aux_sym_1797 → aux_sym_8728 D a :=
  fun ω => auxDef_1784 haq aux_sym_10975 (U ω).1 (U ω).2.1

def aux_sym_3718 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (π : aux_sym_8728 D b × aux_sym_8728 D b →+ aux_sym_8728 D b)
    (U : aux_sym_1797 → aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b) : aux_sym_1797 → aux_sym_8728 D q :=
  fun ω => zmodDef_194 a q (aux_sym_8600 haq aux_sym_10975 U ω) (π (U ω).2.2)

def aux_sym_10016 (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (π : aux_sym_8728 D b × aux_sym_8728 D b →+ aux_sym_8728 D b)
    (U : aux_sym_1797 → aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b) : aux_sym_1797 → aux_sym_8728 D q :=
  fun ω => aux_sym_3718 haq aux_sym_10975 π U ω - auxDef_4519 q (U ω).2.1

theorem aux_decl_107 (bs : Module.Basis D ℤ O) (haq : a ∣ q) (aux_sym_10975 : a ∣ s) (hab : a * b = q)
    {U : aux_sym_1797 → aux_sym_8728 D q × aux_sym_8728 D s × aux_sym_8728 D b × aux_sym_8728 D b} (hU : AuxNs2909 U)
    (π : aux_sym_8728 D b × aux_sym_8728 D b →+ aux_sym_8728 D b) (hπ : Function.Surjective π) :
    AuxNs2909 (aux_sym_352 (fun ω => (U ω).2.1) (aux_sym_3718 haq aux_sym_10975 π U)) ∧
    AuxNs2909 (aux_sym_352 (fun ω => (U ω).2.1) (aux_sym_10016 haq aux_sym_10975 π U)) ∧
    (∀ ω, aux_sym_9833.Field.aux_sym_1850 bs (aux_sym_3718 haq aux_sym_10975 π U ω) = aux_sym_9833.Field.aux_sym_1850 bs (aux_sym_8600 haq aux_sym_10975 U ω) + (a : O) * aux_sym_9833.Field.aux_sym_1850 bs (π (U ω).2.2)) ∧
    (∀ ω, zmodDef_268 bs a (aux_sym_9833.Field.aux_sym_1850 bs (U ω).1) = zmodDef_268 bs a (aux_sym_9833.Field.aux_sym_1850 bs (aux_sym_10016 haq aux_sym_10975 π U ω))) ∧
    aux_sym_297 (fun ω => aux_sym_9833.Field.aux_sym_1850 bs (aux_sym_3718 haq aux_sym_10975 π U ω) ≠ aux_sym_9833.Field.aux_sym_1850 bs (U ω).2.1 + 1 * aux_sym_9833.Field.aux_sym_1850 bs (aux_sym_10016 haq aux_sym_10975 π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : AuxNs2909 (fun ω => ((U ω).2.1, aux_sym_8600 haq aux_sym_10975 U ω, π (U ω).2.2)) :=
    AuxNs2909.comp hU (aux_lem_30302 (aux_decl_330 haq aux_sym_10975 π) (aux_surjective_lem_25 haq aux_sym_10975 π hπ))
  have hi : AuxNs2909 (aux_sym_352 (fun ω => (U ω).2.1) (aux_sym_3718 haq aux_sym_10975 π U)) :=
    aux_lem_17925 h0 ((Equiv.refl _).prodCongr (zmodCardDef hab))
  have hii : AuxNs2909 (aux_sym_352 (fun ω => (U ω).2.1) (aux_sym_10016 haq aux_sym_10975 π U)) :=
    aux_lem_17925 hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (auxDef_4519 q w))
  refine ⟨hi, hii, fun ω => aux_eq_lem_1342 bs hab _ _, fun ω => ?_, ?_⟩
  · rw [aux_eq_lem_2846, aux_eq_lem_2846]
    funext k
    rw [← zmod_eq_lem_190 haq, ← zmod_eq_lem_190 haq]
    have e1 : ZMod.castHom haq (ZMod a) (aux_sym_10016 haq aux_sym_10975 π U ω k) =
        ZMod.castHom haq (ZMod a) (aux_sym_3718 haq aux_sym_10975 π U ω k) - ZMod.castHom aux_sym_10975 (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (aux_sym_3718 haq aux_sym_10975 π U ω k - auxDef_4519 q (U ω).2.1 k) = _
      rw [map_sub, zmod_eq_lem_190 aux_sym_10975]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (aux_sym_3718 haq aux_sym_10975 π U ω k) = aux_sym_8600 haq aux_sym_10975 U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((aux_sym_8600 haq aux_sym_10975 U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [aux_sym_8600, auxDef_1784]
    abel
  · obtain ⟨-, h_step_32482, hind⟩ := aux_sym_3104.1 hii
    have key := aux_sym_9833.Field.card_le_lem_85 bs h_step_32482 (t := fun ω => aux_sym_9833.Field.aux_sym_1850 bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (aux_sym_9833.Field.aux_sym_1850 bs) h))
      (B := s) (fun ω => aux_le_lem_1090 bs _)
    refine le_trans (le_of_eq ?_) key
    refine aux_eq_lem_4678 fun ω => ?_
    have h_step_45126 : auxDef_3892 bs (aux_sym_10016 haq aux_sym_10975 π U ω) (aux_sym_9833.Field.aux_sym_1850 bs (U ω).2.1) = aux_sym_3718 haq aux_sym_10975 π U ω := by
      funext k
      simp only [auxDef_3892, aux_eq_lem_2846, Pi.add_apply, aux_sym_10016, Pi.sub_apply, auxDef_4519, sub_add_cancel]
    rw [h_step_45126, one_mul, add_comm (aux_sym_9833.Field.aux_sym_1850 bs (U ω).2.1)]

end AuxNs4931

open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
theorem aux_sym_288 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs421 m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (W : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 E.υ))
        (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (H₁ H₂ : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
        AuxNs2909 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ AuxNs2909 A₁ ∧ AuxNs2909 A₂ ∧
        aux_sym_297 (fun ω => E.w.algHomDef_175 1 A₁ ω ≠ E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        aux_sym_297 (fun ω => E.w.algHomDef_175 1 A₂ ω ≠ E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        AuxNs2909 D ∧ AuxNs2909 (aux_sym_352 W D) ∧ AuxNs2909 (aux_sym_352 W D₁) ∧ AuxNs2909 (aux_sym_352 W D₂) ∧
        aux_sym_297 (fun ω => E.aux_sym_81 r D ω ≠ E.aux_sym_81 r D₁ ω) ≤ E.sc.τ / 8 ∧
        aux_sym_297 (fun ω => E.aux_sym_81 r D ω ≠ E.aux_sym_81 r D₂ ω) ≤ E.sc.τ / 8 ∧
        aux_sym_297 (fun ω => E.w.algHomDef_175 1 A₁ ω ≠ E.w.algHomDef_175 1 W ω + 1 * E.w.algHomDef_175 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        aux_sym_297 (fun ω => E.w.algHomDef_175 1 A₂ ω ≠ E.w.algHomDef_175 1 W ω + 1 * E.w.algHomDef_175 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.aux_sym_10850
  have aux_sym_4200 : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [AuxNs3964.Υ, AuxNs3964.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have aux_sym_10975 : E.P ^ r ∣ E.auxDef_6353 E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.auxDef_6353 r = E.top := by
    simp only [AuxNs3964.auxDef_6353, AuxNs3964.top]
    rw [← pow_add]
    congr 1
    omega
  have h_step_19600 : E.auxDef_6353 E.υ * E.Υ = E.top := by
    simp only [AuxNs3964.auxDef_6353, AuxNs3964.top, AuxNs3964.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689
    (aux_sym_8728 E.w.D E.top × aux_sym_8728 E.w.D (E.auxDef_6353 E.υ) × aux_sym_8728 E.w.D (E.auxDef_6353 r) × aux_sym_8728 E.w.D (E.auxDef_6353 r)) ∅
  obtain ⟨hA1, hD1, h_step_26509, h_step_48273, hw1⟩ :=
    AuxNs4931.aux_decl_107 (E.w.aux_decl_33 1) haq aux_sym_10975 hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, aux_sym_8433, h_step_1726, h_step_25978, aux_sym_5848⟩ :=
    AuxNs4931.aux_decl_107 (E.w.aux_decl_33 1) haq aux_sym_10975 hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have h_step_15989 : AuxNs2909 (aux_sym_352 (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    AuxNs2909.comp hU (aux_lem_30302 AuxNs4931.aux_sym_2616 AuxNs4931.aux_surjective_lem_20)
  have hτ := E.sc.aux_sym_3445
  obtain ⟨⟨⟨-, h_step_37521⟩, -, -, h_step_49283, h_step_36733, -⟩, -⟩ := E.aux_sym_7415
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ aux_sym_9572 hE.1) h_step_49283
  have h_step_17974 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ h_step_17974 hE.1) h_step_36733
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have h_step_53920 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have h_step_34208 : 1 ≤ E.sc.τ * E.g.β := by
    have h_step_45916 : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right h_step_37521 h_step_45916.le
    rwa [inv_mul_cancel₀ h_step_45916.ne'] at this
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simpa [AuxNs3964.Υ] using this
  have h_step_21241 : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have h_step_48411 : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.auxDef_6353 E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.auxDef_6353 E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.auxDef_6353 E.υ : ℕ) * (E.Υ : ℕ) := by rw [← h_step_19600]; push_cast; ring
    have aux_sym_2439 : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ aux_sym_2439, hq]
    nlinarith [mul_le_mul_of_nonneg_left h_step_21241 hs0.le]
  refine ⟨fun ω => (U ω).1, AuxNs4931.aux_sym_10016 haq aux_sym_10975 (AddMonoidHom.fst _ _) U,
    AuxNs4931.aux_sym_10016 haq aux_sym_10975 (AddMonoidHom.snd _ _) U, AuxNs4931.aux_sym_3718 haq aux_sym_10975 (AddMonoidHom.fst _ _) U,
    AuxNs4931.aux_sym_3718 haq aux_sym_10975 (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, AuxNs4931.aux_sym_8600 haq aux_sym_10975 U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    AuxNs2909.comp hU (aux_lem_30302 (AuxNs4931.aux_decl_182 haq aux_sym_10975) (AuxNs4931.aux_surjective_lem_69 haq aux_sym_10975)),
    aux_sym_10511 hA1, aux_sym_10511 hA2, ?_, ?_, aux_sym_10511 h_step_15989, h_step_15989, hD1, aux_sym_8433, ?_, ?_,
    hw1.trans hbound, aux_sym_5848.trans hbound⟩
  · rw [aux_eq_zero_lem_86 fun ω h => h (h_step_26509 ω)]; positivity
  · rw [aux_eq_zero_lem_86 fun ω h => h (h_step_1726 ω)]; positivity
  · rw [aux_eq_zero_lem_86 fun ω h => h (h_step_48273 ω)]; positivity
  · rw [aux_eq_zero_lem_86 fun ω h => h (h_step_25978 ω)]; positivity

end aux_sym_10207.AuxNs3964.AuxNs6675

end
