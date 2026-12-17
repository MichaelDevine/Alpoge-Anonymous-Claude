import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2047
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class aux_sym_190 {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : AuxStruct261
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] aux_sym_190.alg aux_sym_190.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K}

theorem aux_decl_285 (L : Type) [Field L] [Algebra K L] [aux_sym_6047 K L] (h : AuxStruct261) (r : ∀ q : ℚ, (q : K) ∈ W) : aux_sym_190 W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem aux_sym_85 {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem alg_hom_mem_lem_15 {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ aux_sym_2147 R f :=
  isIntegral_algebraMap (x := (⟨_, alg_hom_mem_of_subring_lem h⟩ : gen R {f}))

theorem aux_sym_5117 {R : Subring K} {f : L} : f ∈ aux_sym_2147 R f :=
  isIntegral_algebraMap (x := (⟨_, aux_sym_6336 rfl⟩ : gen R {f}))

theorem alg_hom_lem_212 {U : ValuationSubring L} (h : AuxNs4698 W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← aux_sym_85, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : aux_sym_190 W] {f x y : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}

instance (V : AuxNs5 L W) : aux_sym_6047 (ResidueField W) V.auxDef_206 := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem aux_lem_20501 (h : AuxNs3684 K V.V x) : Transcendental (ResidueField W) (V.aux_sym_27 x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem aux_lem_11360 (b : AuxNs364 L W) : AuxNs4698 W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem aux_lem_23005 (b : AuxNs364 L W) (x : L) : ¬ AuxNs3684 K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem aux_lem_23645 : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem aux_iff_lem_666 : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem aux_iff_lem_254 : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, aux_sym_85, aux_lem_23645, ← not_lt (a := b.ring.valuation x), aux_iff_lem_666,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem aux_lem_22721 (Q : aux_sym_360 K L) : AuxNs4698 W (aux_sym_4787 W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem aux_lem_33459 (Q : aux_sym_360 K L) (x : L) : ¬ AuxNs3684 K (aux_sym_4787 W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem aux_iff_lem_1981 {Q : aux_sym_360 K L} : x ∈ aux_sym_4787 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem aux_lt_lem_315 {Q : aux_sym_360 K L} (h : Q.1 x < 1) : (aux_sym_4787 W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.aux_iff_lem_914 h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem aux_lem_2632 : (aux_decl_481 W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem aux_lem_554 : x ∈ aux_sym_2147 (⊤ : Subring K) f ↔ ∀ Q : aux_sym_360 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem aux_sym_7997 : x ∈ aux_sym_2147 W.toSubring f ↔ (∀ Q : aux_sym_360 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ aux_decl_481 W f, x ∈ V.V := by
  rw [← aux_lem_554 (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem aux_lem_2089 (hV : V ∈ aux_decl_481 W f) (h : x ∈ aux_sym_2147 W.toSubring f) : x ∈ V.V := ((aux_sym_7997 hf).1 h).2 V hV

theorem aux_lem_30767 (hU : AuxNs4698 W U) (h : f ∈ U) :
    x ∈ aux_decl_367 W f U ↔ ∃ s ∈ aux_sym_2147 W.toSubring f, U.valuation s = 1 ∧ s * x ∈ aux_sym_2147 W.toSubring f :=
  (H.h.fld_2605 K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem aux_le_lem_583 (hU : AuxNs4698 W U) (h : f ∈ U) : aux_sym_2147 W.toSubring f ≤ aux_decl_367 W f U := fun x hx =>
  (aux_lem_30767 hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem aux_lem_1651 (hU : AuxNs4698 W U) (h : x ∈ aux_decl_367 W f U) : x ∈ U := (H.h.fld_2605 K L W H.rat f hf U hU).2.2.1 h

theorem aux_mem_lem_2436 (hU : AuxNs4698 W U) (h : x ∈ aux_decl_367 W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ aux_decl_367 W f U :=
  (H.h.fld_2605 K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem aux_lem_27802 (hU : AuxNs4698 W U) : aux_decl_367 W f⁻¹ U = aux_decl_367 W f U := (H.h.fld_2605 K L W H.rat f hf U hU).2.1

theorem aux_lt_lem_761 (hU : AuxNs4698 W U) (hU' : AuxNs4698 W U') (e : aux_decl_367 W f U = aux_decl_367 W f U') (h : x ∈ aux_decl_367 W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.fld_2605 K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem aux_eq_lem_3253 (hU : AuxNs4698 W U) (hU' : AuxNs4698 W U') (e : aux_decl_367 W f U = aux_decl_367 W f U') (h : x ∈ aux_decl_367 W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (aux_sym_85.2 (aux_lem_1651 hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (aux_lt_lem_761 hf hU' hU e.symm (e ▸ h) c).ne h')

theorem aux_mem_lem_1986 (hU : AuxNs4698 W U) (hU' : AuxNs4698 W U') (e : aux_decl_367 W f U = aux_decl_367 W f U') (h : f ∈ U) : f ∈ U' :=
  aux_lem_1651 hf hU' (e ▸ aux_le_lem_583 hf hU h aux_sym_5117)

theorem aux_le_lem_10284 (h : f ∈ b.ring) (hx : x ∈ aux_sym_2147 W.toSubring f) : b.2.1 (b.1.aux_sym_27 x) ≤ 1 :=
  (aux_lem_23645.1 (aux_lem_1651 hf (aux_lem_11360 b) (aux_le_lem_583 hf (aux_lem_11360 b) h hx))).2

omit hf in
theorem alg_hom_eq_lem_328 (h : x ∈ V.V) (a : W) :
    V.aux_sym_27 (x - algebraMap K L a) = V.aux_sym_27 x - algebraMap _ _ (residue W a) := by
  rw [V.aux_eq_lem_5028 h ((V.above _).2 a.2), V.aux_sym_4371]

omit hf in
theorem alg_hom_lem_17 (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := aux_lem_23645.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.aux_sym_27 x))
  exact ⟨a, aux_iff_lem_666.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [alg_hom_eq_lem_328 h1, e]; exact b.2.aux_lem_12156 h2⟩⟩

theorem aux_lem_12325 (h : f ∈ b.ring) (e : b.aux_decl_367 f = b'.aux_decl_367 f) (hx : x ∈ b.aux_decl_367 f) :
    b.2.ev (b.1.aux_sym_27 x) = b'.2.ev (b'.1.aux_sym_27 x) := by
  have m := aux_lem_1651 hf (aux_lem_11360 b) hx
  have m' := aux_lem_1651 hf (aux_lem_11360 b') (show x ∈ b'.aux_decl_367 f from e ▸ hx)
  obtain ⟨a, ha⟩ := alg_hom_lem_17 m
  have ha' := aux_lt_lem_761 hf (aux_lem_11360 b) (aux_lem_11360 b') e
    (sub_mem hx (aux_le_lem_583 hf (aux_lem_11360 b) h (alg_hom_mem_lem_15 a.2))) ha
  have h1 := (aux_iff_lem_666.1 ha).2
  have h2 := (aux_iff_lem_666.1 ha').2
  rw [alg_hom_eq_lem_328 (aux_lem_23645.1 m).1] at h1
  rw [alg_hom_eq_lem_328 (aux_lem_23645.1 m').1] at h2
  rw [b.2.aux_sym_4299 h1, b'.2.aux_sym_4299 h2]

theorem aux_lem_4192 (h : f ∈ b.ring) (e : b.aux_decl_367 f = b'.aux_decl_367 f) (hx : x ∈ aux_sym_2147 W.toSubring f) (hy : y ∈ aux_sym_2147 W.toSubring f)
    (hu : b.2.1 (b.1.aux_sym_27 y) = 1) : b.2.ev (b.1.aux_sym_27 x / b.1.aux_sym_27 y) = b'.2.ev (b'.1.aux_sym_27 x / b'.1.aux_sym_27 y) := by
  have x1 := aux_le_lem_583 hf (aux_lem_11360 b) h hx
  have aux_sym_2778 := aux_le_lem_583 hf (aux_lem_11360 b) h hy
  have u1 := aux_iff_lem_254.2 ⟨(aux_lem_23645.1 (aux_lem_1651 hf (aux_lem_11360 b) aux_sym_2778)).1, hu⟩
  have aux_sym_8753 := (aux_iff_lem_254.1 (aux_eq_lem_3253 hf (aux_lem_11360 b) (aux_lem_11360 b') e aux_sym_2778 u1)).2
  rw [← b.1.aux_eq_lem_15086 (aux_lem_23645.1 (aux_lem_1651 hf (aux_lem_11360 b) x1)).1 (b.1.aux_iff_lem_786.1 fun c => by simp [c] at hu),
    ← b'.1.aux_eq_lem_15086 (aux_lem_23645.1 (aux_lem_1651 hf (aux_lem_11360 b') (show x ∈ b'.aux_decl_367 f from e ▸ x1))).1
      (b'.1.aux_iff_lem_786.1 fun c => by simp [c] at aux_sym_8753), div_eq_mul_inv]
  exact aux_lem_12325 hf h e (mul_mem x1 (aux_mem_lem_2436 hf (aux_lem_11360 b) aux_sym_2778 u1))

theorem aux_sym_226 (x0 : x ≠ 0) (hx : ∀ Q : aux_sym_360 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ aux_decl_481 W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ aux_sym_2147 W.toSubring f := by
  choose a ha using fun V : AuxNs5 L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (aux_lem_2632 (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (aux_sym_7997 hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← aux_sym_85, map_div₀, ha, ← map_div₀, ← map_div₀, aux_sym_85, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem aux_lem_6606 (hx : x ∈ aux_sym_2147 W.toSubring f) (h : ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ aux_sym_2147 W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, aux_sym_3731, ⟨V, hV, e⟩, m⟩ := aux_sym_226 (W := W) hf x0 ((aux_sym_7997 hf).1 hx).1
  have := (alg_hom_lem_212 V.above).1 (e ▸ (V.aux_lem_5454 (aux_lem_2089 hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end aux_sym_5167.AuxNs99.AuxNs2047
