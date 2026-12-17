module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.ZMod.ZmodPrimeNnreal43
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

theorem nonempty_of_number_field_lem (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def numberFieldDef_21 (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (nonempty_of_number_field_lem L)

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def aux_sym_10653 (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def aux_sym_1597 (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def finsetDef_213 (Y N' : ℕ) : Finset aux_sym_247 := aux_sym_9833.finsetDef_12 Y (w.aux_sym_1597 Y N')

structure AuxNs6106 (ω : AuxNs26) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  fld_1166 : 0 < m₀
  fld_110 : (m₀ : ℝ) ≤ w.aux_sym_9065
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.aux_sym_10653 Y ≤ w.aux_sym_9065 * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.aux_sym_9065 * w.aux_sym_10653 Y
  unit : ∀ P ∈ ω.S, w.aux_sym_3555 P 1 H ≠ 0
  number_field_fld_2 : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.aux_sym_10653 Y
  aux_sym_2873 : ∀ P ∈ ω.S, w.aux_sym_3555 P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  aux_sym_9977 : ∀ P ∈ ω.S, w.aux_sym_3555 P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem AuxNs1736.aux_nonempty_lem_24 {ω : AuxNs26} {Y : ℕ} {ζ : ℝ} (h : w.AuxNs1736 ω Y ζ) :
    Nonempty (w.AuxNs6106 ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, h_step_13798, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, h_step_13798,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def AuxNs1736.aux_decl_135 {ω : AuxNs26} {Y : ℕ} {ζ : ℝ} (h : w.AuxNs1736 ω Y ζ) : w.AuxNs6106 ω Y ζ :=
  Classical.choice (AuxNs1736.aux_nonempty_lem_24 w h)

namespace AuxNs6106
variable {w} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ} (T : w.AuxNs6106 ω Y ζ)

theorem aux_lem_20661 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.aux_sym_1597 Y N') ≃ aux_sym_8728 w.D (Y * N'), ∀ a a' x x',
      aux_sym_1850 (w.aux_decl_33 β) (ψ (a, x)) - aux_sym_1850 (w.aux_decl_33 β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.aux_decl_33 β
  let f : aux_sym_8728 w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (aux_sym_1850 b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have aux_sym_3024 : ∀ s t : 𝓞 L, zmodDef_268 b (Y * N') s = zmodDef_268 b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← aux_iff_lem_1756 b, ← aux_eq_lem_477, map_sub, aux_eq_lem_477, aux_eq_lem_477, h, sub_self]
  have aux_sym_1264 : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply aux_sym_3024
    rw [aux_eq_lem_9790, aux_eq_lem_2846, aux_eq_lem_2846, aux_eq_lem_2846]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨zmodDef_268 b (Y * N') t, aux_sym_3024 _ _ (aux_eq_lem_2846 b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → aux_sym_8728 w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← aux_sym_1264, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : aux_sym_8728 w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [aux_sym_1264, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ aux_sym_8728 w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have h_step_4286 : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [h_step_4286]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have h_step_32201 : Nat.card (aux_sym_8728 w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.aux_sym_1597 Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, h_step_4286, h_step_32201] at h
    unfold aux_sym_1597
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.aux_sym_1597 Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let aux_sym_7699 : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, h_step_4286, Nat.card_zmod])
  let aux_sym_8077 : K ≃ ZMod (w.aux_sym_1597 Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(aux_sym_7699.prodCongr aux_sym_8077).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (aux_sym_7699.symm a) + (aux_sym_8077.symm x).1) = f (s (aux_sym_7699.symm a') + (aux_sym_8077.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def aux_sym_18 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.aux_sym_1597 Y N') ≃ aux_sym_8728 w.D (Y * N') :=
  (T.aux_lem_20661 β N').choose

def algHomDef_98 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : aux_sym_1797 → aux_sym_8728 w.D (Y * N') :=
  fun o => T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 (w.aux_sym_1597 Y N') 1 o)

def algHomDef_73 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : aux_sym_1797 → aux_sym_8728 w.D (Y * N') :=
  fun o => T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 (w.aux_sym_1597 Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : aux_sym_1797 → 𝓞 L := w.algHomDef_175 β (T.algHomDef_98 β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : aux_sym_1797 → 𝓞 L := w.algHomDef_175 β (T.algHomDef_73 β N')

open Classical in
def aux_sym_3093 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : aux_sym_1797 → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def aux_sym_118 (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def aux_sym_2277 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : aux_sym_1797 → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.aux_sym_3093 β N' o

def AuxNs34 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : aux_sym_1797 → ℤ := fun o =>
  numberFieldDef_21 L (T.aux_sym_2277 β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → aux_sym_1797 → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end AuxNs6106

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
