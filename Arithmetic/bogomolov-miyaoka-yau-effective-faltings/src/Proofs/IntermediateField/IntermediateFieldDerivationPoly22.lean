import Proofs.Valuation.ValuationPolyMatrixLt
import Proofs.Valuation.ValuationDerivationLocalRingDefs

namespace aux_sym_5167.AuxNs99.AuxNs5329
open aux_sym_6463.V IsLocalRing Module Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → aux_sym_360 K L}
  {d : Derivation K L L} {C : aux_sym_4569 K L} {f η : L} {n : ℕ} {e : Fin n → L}

theorem aux_sym_8530.aux_sym_79 (H : aux_sym_8530 W Q d C f η) : Transcendental K f := H.aux_sym_939.elim fun ν _ => ν.tr

theorem aux_lem_17713 {R : Subring K} (e : Fin n → L) (i : Fin n) : AuxNs1362 R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

variable [IsAlgClosed K] [aux_sym_6047 K L]

theorem aux_sym_8530.aux_iff_lem_47 (H : aux_sym_8530 W Q d C f η) (y : L) :
    η * y ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j))) ↔ y ∈ aux_sym_2217 (2 • (aux_sym_3308 K f)⁻) := by
  rcases eq_or_ne y 0 with rfl | aux_sym_3129
  · simp
  · rw [aux_iff_lem_1617 aux_sym_3129, aux_iff_lem_1617 (mul_ne_zero H.ne aux_sym_3129), aux_lem_28156 H.ne aux_sym_3129, ← H.div, add_comm (aux_sym_3308 K η) (aux_sym_3308 K y), add_assoc]

theorem aux_lem_32079 {P : aux_sym_360 K L} (hP : P.1 f ≤ 1) : (2 • (aux_sym_3308 K f)⁻) P = 0 := by
  have := (P.aux_lem_29087 f).2 hP
  rw [← aux_eq_lem_1001] at this
  simp [negPart_def, this]

theorem aux_sym_8530.aux_sym_147 (H : aux_sym_8530 W Q d C f η) : auxDef_2470 W d 16 (C + ∑ j, aux_sym_283 (Q j)) f η :=
  ⟨H.unit, fun P hP => by
    rw [eq_neg_iff_add_eq_zero, ← aux_eq_lem_1001, ← Finsupp.add_apply, H.div, aux_lem_32079 hP]⟩

variable [CharZero K] (h : AuxStruct190) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem aux_mem_lem_2435 (tr : Transcendental K f) {x : L} (hx : x ∈ aux_sym_2217 (2 • (aux_sym_3308 K f)⁻))
    (hV : ∀ V ∈ aux_decl_481 W f, x ∈ V.V) : x ∈ aux_sym_2147 W.toSubring f := by
  obtain ⟨-, -, -, a, b, -⟩ := h.closure K L W hW f tr
  refine (b x).2 ⟨(a x).2 fun P hP => ?_, hV⟩
  have := exp_iff_lem_10.1 hx P
  rwa [aux_lem_32079 hP] at this

theorem aux_sym_8530.aux_eq_lem_8478 (H : aux_sym_8530 W Q d C f η) (hs : ∀ y, AuxNs1362 W.toSubring e y ↔
    y ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j))) ∧ ∀ V ∈ aux_decl_481 W f, y / η ∈ V.V) :
    gen W.toSubring (Set.range fun i => e i / η) = aux_sym_2147 W.toSubring f := by
  obtain ⟨ν, -, deg⟩ := H.aux_sym_939
  refine le_antisymm (aux_lem_7105.2 ⟨fun a ha => of_subring_lem_8 _ _ (alg_hom_mem_of_subring_lem ha), ?_⟩)
    ((h.generate K L W hW f m Q ν deg).trans (aux_lem_7105.2 ⟨fun a ha => alg_hom_mem_of_subring_lem ha, fun x hx => ?_⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, b⟩ := (hs _).1 (aux_lem_17713 e i)
    exact aux_mem_lem_2435 h hW ν.tr ((H.aux_iff_lem_47 _).1 (by rwa [mul_div_cancel₀ _ H.ne])) b
  · obtain ⟨a, ha, c⟩ := (hs (η * x)).2 ⟨(H.aux_iff_lem_47 x).2 hx.1, by
      rw [mul_div_cancel_left₀ _ H.ne]; exact hx.2⟩
    have : x = ∑ i, algebraMap K L (a i) * (e i / η) := by
      rw [← mul_div_cancel_left₀ x H.ne, c, Finset.sum_div]
      simp only [Algebra.smul_def, mul_div_assoc]
    rw [this]
    exact sum_mem fun i _ => mul_mem (alg_hom_mem_of_subring_lem (ha i)) (aux_sym_6336 ⟨i, rfl⟩)

theorem aux_lem_415 (tr : Transcendental K f) {s : Set L} (hs : gen W.toSubring s = aux_sym_2147 W.toSubring f) :
    aux_sym_2147 (⊤ : Subring K) f ≤ gen (⊤ : Subring K) s := fun x hx => by
  obtain ⟨fin, -, -, -, b, -⟩ := h.closure K L W hW f tr
  have : ∀ V : AuxNs5 L W, ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * x ∈ V.V := fun V => by
    by_cases c : x ∈ V.V
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using c⟩
    obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 V).2.1 x
    have aux_sym_2268 : a ∉ W := by rwa [← V.above, ← V.V.valuation_le_one_iff, ← ha, V.V.valuation_le_one_iff]
    have a0 : a ≠ 0 := fun z => aux_sym_2268 (z ▸ zero_mem _)
    refine ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left aux_sym_2268, inv_ne_zero a0, (V.V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0]
    simp
  choose a aux_sym_9400 a0 ha using this
  have p0 : ∏ V ∈ fin.toFinset, a V ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => a0 V
  have : algebraMap K L (∏ V ∈ fin.toFinset, a V) * x ∈ aux_sym_2147 W.toSubring f := by
    refine (b _).2 ⟨mul_mem (of_subring_lem_8 _ _ (alg_hom_mem_of_subring_lem trivial)) hx, fun V hV => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (fin.mem_toFinset.2 hV), map_mul, mul_assoc]
    exact mul_mem ((V.above _).2 (prod_mem fun V _ => aux_sym_9400 V)) (ha V)
  have := mul_mem (alg_hom_mem_of_subring_lem (a := (∏ V ∈ fin.toFinset, a V)⁻¹) (Subring.mem_top _))
    (aux_lem_3770 le_top subset_rfl (hs.ge this))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ p0, map_one, one_mul] at this

theorem aux_sym_8530.AuxNs334 (hd : d ≠ 0) (hC : AuxNs5102 d C) (H : aux_sym_8530 W Q d C f η) : ∃ s : Finset (AuxStruct121 K L m),
    (∀ c ∈ s, c.φ = f ∧ c.auxDef_1945 W ⊤ ∧ c.aux_sym_8606 W.toSubring Q ∧ subringDef_37 (c.ring W.toSubring) (η / c.aux_decl_95 Q d ^ 16)) ∧
      ∃ β : AuxStruct121 K L m → L, (∀ c, β c ∈ aux_sym_2147 W.toSubring f) ∧ ∑ c ∈ s, β c * c.val c.h = 1 := by
  obtain ⟨ν, t, -⟩ := H.aux_sym_939
  let S : Set (AuxStruct121 K L m) := {c | c.φ = f ∧ c.auxDef_1945 W ⊤ ∧ c.aux_sym_8606 W.toSubring Q ∧
    subringDef_37 (c.ring W.toSubring) (η / c.aux_decl_95 Q d ^ 16)}
  have const : ∀ a ∈ W, algebraMap K L a ∈ aux_sym_2147 W.toSubring f := fun a ha => of_subring_lem_8 _ _ (alg_hom_mem_of_subring_lem ha)
  have mem : ∀ c ∈ S, c.val c.h ∈ aux_sym_2147 W.toSubring f := by
    rintro c ⟨rfl, c₁, c₂, -⟩
    exact aux_mem_lem_1421 c (of_subring_lem_8 _ _ (aux_sym_6336 rfl)) c₁.1 fun i j => const _ (c₂.coeff i j).2
  let v : AuxStruct121 K L m → aux_sym_2147 W.toSubring f := fun c => if hc : c ∈ S then ⟨_, mem c hc⟩ else 0
  have aux_sym_6589 : ∀ c ∈ S, (v c : L) = c.val c.h := fun c hc => by simp only [v, dite_eq_left hc]
  have top : Ideal.span (v '' S) = ⊤ := by
    by_contra ne
    obtain ⟨U₀, le, hU₀⟩ := Ideal.image_subset_nonunits_valuationSubring _ ne
    obtain ⟨U, aux_sym_1303, hU⟩ := aux_lem_32368 (W := W) U₀ fun a ha => le (const a ha)
    have lt : ∀ c ∈ S, U.valuation (c.val c.h) < 1 := fun c hc =>
      hU _ (U₀.mem_nonunits_iff.1 (hU₀ ⟨v c, Ideal.subset_span ⟨c, hc, rfl⟩, aux_sym_6589 c hc⟩))
    obtain ⟨c, p, c₁, hp, c₂, c₃⟩ := h.aux_sym_3399 K L W hW f m Q ν t d C hd hC 16 η H.aux_sym_147
    have := lt c ⟨c₁, c₃⟩
    rw [c₂, AuxStruct121.val, aevalAeval_C, c₁] at this
    obtain ⟨a, aux_sym_9400, ha⟩ := aux_lem_159 (W := W) U hp (fun i => by simpa [c₂] using (c₃.2.1.coeff 0 i).2) this
    obtain ⟨c, c₁, c₂, c₃⟩ := (h.aux_sym_10633 K L W hW f m Q ν t d C hd hC).2.2 16 η H.aux_sym_147 U aux_sym_1303
      (fun c => ha.not_ge (c.2 a)) (by
        simpa using add_mem ((U.valuation_le_one_iff _).1 ha.le) ((aux_sym_1303 a).2 aux_sym_9400))
    have hc : c ∈ S := ⟨c₁, ⟨c₂.1, c₂.2.1, fun _ _ => trivial⟩, c₃⟩
    exact (lt c hc).ne (aux_lem_65 c₃.1.ne ((U.valuation_le_one_iff _).1 (lt c hc).le)
      (c₂.2.2 (aux_sym_6336 (by simp))))
  obtain ⟨s, hs, β, hβ⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨s, fun c hc => hs hc, fun c => if hc : c ∈ s then β ⟨c, hc⟩ else 0, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, zero_mem _]
  · have := congrArg (Subring.subtype _) hβ
    rw [map_sum, map_one] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by simp [aux_sym_6589 c (hs c.2)]

theorem aux_decl_343 (tr : Transcendental K f) (he : ∀ i, e i ∈ aux_sym_2147 W.toSubring f)
    (hi : LinearIndependent (ResidueField W) fun i (V : aux_decl_481 W f) => V.1.aux_sym_27 (e i)) :
    ∃ (γ : Fin n → L) (p : Fin n → Fin n → K[X]) (i : Fin n → ℕ), (∀ a, γ a ∈ aux_sym_2147 W.toSubring f) ∧
    (∀ a a', polyTraceAevalDef f (e a * γ a') (p a a')) ∧
      subringDef_37 W.toSubring (Matrix.of fun a a' => (p a a').coeff (i a')).det := by
  obtain ⟨-, -, -, -, b, T, -⟩ := h.closure K L W hW f tr
  choose p hp aux_sym_5994 using fun (a : Fin n) (γ : aux_sym_2147 W.toSubring f) => T _ (mul_mem (he a) γ.2)
  let w : aux_sym_2147 W.toSubring f × ℕ → Fin n → W := fun x a => ⟨(p a x.1).coeff x.2, aux_sym_5994 _ _ _⟩
  obtain ⟨σ, hσ⟩ := aux_ne_zero_lem_878 (fun x a => residue W (w x a)) fun c hc => by
    choose c' hc' using fun a => residue_surjective (c a)
    have small := (h.frame K L W hW f tr).2.1 (∑ a, algebraMap K L (c' a) * e a)
      (sum_mem fun a _ => mul_mem (of_subring_lem_8 _ _ (alg_hom_mem_of_subring_lem (c' a).2)) (he a)) fun β hβ q i hq => by
        have : q = ∑ a, (c' a : K) • p a ⟨β, hβ⟩ := by
          refine transcendental_iff_injective.1 tr ?_
          rw [← hq, map_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, ← hp, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
          rfl
        have z := hc (⟨β, hβ⟩, i)
        simp only [← hc', ← map_mul, ← map_sum] at z
        rw [residue_eq_zero_iff, W.valuation_lt_one_iff] at z
        simpa [this, w] using z
    refine funext (Fintype.linearIndependent_iff.1 hi c (funext fun V => ?_))
    have aux_sym_10544 := fun a => ((b _).1 (he a)).2 V.1 V.2
    have := (V.1.aux_lem_5454 ((V.1.V.valuation_le_one_iff _).1 (small V.1 V.2).le)).2 (small V.1 V.2)
    have e' : ∑ a, algebraMap K L (c' a) * e a = (∑ a, V.1.aux_sym_362 (c' a) * ⟨e a, aux_sym_10544 a⟩ : V.1.V) := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e', V.1.aux_eq_lem_15568, map_sum] at this
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, ← hc', V.1.aux_eq_lem_3681 (aux_sym_10544 a)]
    rfl
  refine ⟨fun a => (σ a).1, fun a a' => p a (σ a').1, fun a => (σ a).2, fun a => (σ a).1.2, fun a a' => hp _ _, ?_⟩
  let M : Matrix (Fin n) (Fin n) W := .of fun a a' => w (σ a') a
  have u : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; exact hσ
  have e' : (Matrix.of fun a a' => (p a (σ a').1).coeff (σ a').2).det = (M.det : K) := (W.subtype.map_det M).symm
  have v := (W.valuation_eq_one_iff _).1 u
  rw [e']
  exact ⟨fun z => by simp [z] at v, M.det.2, (W.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])⟩

end aux_sym_5167.AuxNs99.AuxNs5329
