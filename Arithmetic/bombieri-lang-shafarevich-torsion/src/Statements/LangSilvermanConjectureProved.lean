import Statements.LangSilvermanConjecture
import Proofs.General.AuxLemmas131

noncomputable section
namespace LangSilvermanConjectureProof

open NumberField

theorem aux_eq_lem_11606 :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @_root_.aux_sym_5167.aux_sym_6953.aux_sym_3788 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @_root_.aux_sym_5167.aux_sym_6953.IsAbovePlaceInternal ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @_root_.aux_sym_5167.aux_sym_6953.normalizedLogAbs_2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @_root_.aux_sym_5167.aux_sym_6953.InLogLatticeInternal ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @_root_.aux_sym_5167.aux_sym_6953.AuxNs6036.schemeDef_53 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @_root_.aux_sym_5167.aux_sym_6953.AuxNs6036.aux_sym_3936 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.aux_sym_5167.aux_sym_6953.AuxNs6036.AuxNs3302 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.aux_sym_5167.aux_sym_6953.IsCompositumInternal ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.RegularOnInternal ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.IsSmoothPlaceInternal ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.smoothMultipliers_2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs50 ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @_root_.aux_sym_3085.aux_decl_563 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def aux_sym_1392 {F : Type} [Field F] (A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, aux_sym_1392 (toA A) = A) ∧ ∀ A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 F, toA (aux_sym_1392 A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : _root_.aux_sym_3085.aux_decl_563} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.aux_sym_5167.aux_sym_6953.AuxNs1953 K (toA A).auxDef_212 (toA A).dim where
  ring := ω.ring
  fld_143 := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : _root_.aux_sym_5167.aux_sym_6953.AuxNs1953 K (toA A).auxDef_212 (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.fld_143
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : _root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4412 (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  fld_16 := 𝒩.quasiCompact
  aux_sym_7162 := 𝒩.generic
  isPullback := 𝒩.isPullback

def auxDef_2092 (𝒩 : _root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4412 (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.fld_16
  generic := 𝒩.aux_sym_7162
  isPullback := 𝒩.isPullback

def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : _root_.aux_sym_3085.AuxNs43 (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def aux_decl_580 (c : _root_.aux_sym_3085.AuxNs43 (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

set_option maxHeartbeats 1000000 in
theorem iff_of_number_field_lem_10 [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ _root_.aux_sym_3085.AuxNs1162 (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (auxDef_2092 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem iff_of_number_field_lem_6 [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ _root_.aux_sym_3085.Poly.Over (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (auxDef_2092 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem langSilverman_iff : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ _root_.aux_sym_3085.Poly.auxDef_9592 :=
  ⟨fun h K _ A m c hd P hP => (iff_of_number_field_lem_10 (aux_sym_1392 A) _).1 (h K (aux_sym_1392 A) m (aux_decl_580 (A := aux_sym_1392 A) c) hd P hP),
    fun h K _ A m c hd P hP => (iff_of_number_field_lem_10 A _).2 (h K (toA A) m (toE c) hd P hP)⟩

set_option maxHeartbeats 1000000 in
theorem overGround_iff : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ _root_.aux_sym_3085.Poly.auxDef_9782 :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (iff_of_number_field_lem_6 (aux_sym_1392 A) _).1 ((h K (aux_sym_1392 A) m (aux_decl_580 (A := aux_sym_1392 A) c) hd).1 P hP),
        fun t ht => (iff_of_number_field_lem_6 (aux_sym_1392 A) _).1 ((h K (aux_sym_1392 A) m (aux_decl_580 (A := aux_sym_1392 A) c) hd).2.1 t ht),
        fun r P hl hP => (iff_of_number_field_lem_6 (aux_sym_1392 A) _).1 ((h K (aux_sym_1392 A) m (aux_decl_580 (A := aux_sym_1392 A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (iff_of_number_field_lem_6 A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (iff_of_number_field_lem_6 A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (iff_of_number_field_lem_6 A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

set_option maxHeartbeats 1000000 in
theorem heightGap_iff : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ _root_.aux_sym_3085.Poly.AuxNs4035 :=
  ⟨fun h K _ A m c => h K (aux_sym_1392 A) m (aux_decl_580 (A := aux_sym_1392 A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @CanonicalHeightBounds.aux_lem_26802) ∧ (type_of% @CanonicalHeightBounds.aux_lem_1060) ∧ (type_of% @CanonicalHeightBounds.aux_sym_10411)) :=
  and_congr langSilverman_iff (and_congr overGround_iff heightGap_iff)

theorem aux_sym_8590 : LangSilvermanConjecture.Statement :=
  iff.2 ⟨CanonicalHeightBounds.aux_lem_26802, CanonicalHeightBounds.aux_lem_1060, CanonicalHeightBounds.aux_sym_10411⟩

end LangSilvermanConjectureProof
end
