import Proofs.IntermediateField.IntermediateFieldValuationPolyLe13

noncomputable section
namespace aux_sym_5167.AuxNs99
namespace AuxNs3036
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L] {m : ℕ}
  {Q : Fin m → aux_sym_360 K L} {R : Subring K} {c : AuxStruct121 K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem alg_hom_lem_212 {U : ValuationSubring L} (h : AuxNs4698 W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem aux_iff_lem_1435 {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem aux_decl_288 (h : AuxStruct146) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.aux_sym_8606 W.toSubring Q) (aux_sym_3952 : c.z ∈ aux_sym_2147 W.toSubring c.φ)
    (lc : aux_sym_2147 W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (aux_sym_1303 : AuxNs4698 W U) (h_step_47888 : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.aux_decl_124 Q) < 1 ↔ ∃ j, aux_decl_367 W f U = aux_decl_367 W f (aux_sym_4787 W (Q j)) := by
  have lw := h.fld_2605 K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have h_step_731 : aux_sym_2147 W.toSubring c.φ ≤ U.toSubring := aux_lem_18066 (fun a m => (aux_sym_1303 a).2 m) h_step_47888
  have aux_sym_519 : ∀ a ∈ W.toSubring, algebraMap K L a ∈ aux_sym_2147 W.toSubring c.φ := fun a m => of_subring_lem_8 (alg_hom_mem_of_subring_lem m)
  have h_step_23937 : c.φ ∈ aux_sym_2147 W.toSubring c.φ := of_subring_lem_8 (aux_sym_6336 rfl)
  have hB : c.val c.h ∈ aux_sym_2147 W.toSubring c.φ := aux_mem_lem_1421 aux_sym_519 h_step_23937 aux_sym_3952 fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.aux_sym_6215 = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have aux_sym_3679 : ∀ j y, (Q j).1 y ≤ 1 → (aux_sym_4787 W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).aux_lem_12156 l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).aux_iff_lem_914 this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.aux_sym_6215 = some j := Option.ne_none_iff_exists'.1 fun e => by simp [AuxStruct121.aux_decl_124, e] at l
    obtain ⟨aux_sym_2863, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have h_step_24890 : c.ring W.toSubring ≤ U.toSubring := aux_lem_21301 (fun a m => (aux_sym_1303 a).2 m) h_step_47888 (h_step_731 aux_sym_3952) (aux_mem_lem_2751 U hh)
    have h_step_27011 : c.ring W.toSubring ≤ (aux_sym_4787 W (Q j)).toSubring := aux_lem_7105.2 ⟨fun a m => (aux_sym_2863 a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, aux_sym_10896, -, -, ha⟩ := h.aux_sym_9361 K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (aux_sym_4787 W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (h_step_27011 m)
      obtain ⟨b, aux_sym_8738⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (alg_hom_mem_of_subring_lem w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ aux_mem_lem_2766.1) (r _ aux_mem_lem_2766.2.2)))
        exact (Q j).aux_lem_12156 l')
      have aux_sym_8738 : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val aux_sym_8738
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← aux_sym_8738, map_mul, aux_sym_10896]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (h_step_24890 b.2))).trans_lt l
      rw [aux_iff_lem_231 U (h_step_24890 m), aux_iff_lem_231 _ (h_step_27011 m), aux_iff_lem_1435 U this, aux_iff_lem_1435 _ (aux_sym_3679 j y l'), alg_hom_lem_212 aux_sym_1303,
        alg_hom_lem_212 aux_sym_2863]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U aux_sym_1303).1 _ hφ h_step_47888, (lw _ aux_sym_2863).1 _ hφ (h_step_27011 aux_mem_lem_2766.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨aux_sym_2863, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ aux_sym_2147 W.toSubring c.φ, y ∈ aux_decl_367 W f U := fun y m =>
      ((lw U aux_sym_1303).1 _ hφ h_step_47888 y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ aux_decl_367 W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ aux_sym_2863).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ h_step_23937)
    have em := on j φQ.1 (le _ ((lw U aux_sym_1303).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.aux_decl_124 Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [AuxStruct121.aux_decl_124, em]]
    exact (((lw _ aux_sym_2863).2.2.2.2.2.2.2.1 U aux_sym_1303).1 e.symm _ (e ▸ lo _ (sub_mem h_step_23937 (aux_sym_519 _ φQ.2)))).2 (aux_sym_3679 j _ φQ.1)

theorem inj (h : AuxStruct146) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : AuxNs5 L W} (hV : aux_decl_481 W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = aux_sym_2147 W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.auxDef_206)
    (hi : ∀ a, i (r a) = V.aux_sym_27 (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.auxDef_206)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.aux_sym_27 y) : Function.Injective Λ := by
  have aux_sym_6617 : V ∈ aux_decl_481 W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ aux_sym_6617).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V aux_sym_6617
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have aux_sym_625 : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.aux_sym_27 (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.aux_sym_6601 ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.aux_sym_3771 (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := aux_sym_625 t
  rw [eq, V.aux_lem_5454 (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have h_step_17221 := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (alg_hom_lem_212 V.above a).1 (ha ▸ ht)
  have aux_sym_9400 := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (of_subring_lem_8 (alg_hom_mem_of_subring_lem trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ h_step_17221, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, aux_sym_9400⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [h_step_17221]))
  have aux_sym_6612 : r ⟨a, aux_sym_9400⟩ = 0 := i.injective (by rw [hi, map_zero, V.aux_lem_5454 ((V.above a).2 aux_sym_9400), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, aux_sym_6612, zero_tmul, zero_mul]

end AuxNs3036
open AuxNs3036 aux_sym_6463.V IsLocalRing

theorem aux_lem_25407 (h : AuxStruct146) : AuxNs3918 := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, aux_sym_10091⟩ := (h.aux_sym_10485 K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.aux_sym_8606 R Q d k → c ∈ Δ.aux_sym_10633 b → Δ.ring R b ≤ c.ring R := fun g m =>
    aux_lem_7105.2 ⟨fun _ => alg_hom_mem_of_subring_lem, Set.range_subset_iff.2 (g.aux_sym_7565 _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun aux_sym_7208 aux_sym_10448 V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact of_subring_lem_6 h (g'.aux_sym_7565 b c m).2.1 ((g'.aux_sym_7565 b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => aux_sym_7208 (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, aux_decl_481 W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have aux_sym_6617 : ∀ b, V ∈ aux_decl_481 W (Δ.φ b) := fun b => hV' b ▸ rfl
  have h_step_35810 : ∀ b, Δ.ring R b ≤ aux_sym_2147 W.toSubring (Δ.φ b) := fun b => can b ▸ aux_lem_3770 aux_sym_7208 subset_rfl
  have le' : ∀ b, aux_sym_2147 W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => aux_lem_18066 (fun a m => (V.above a).2 m) (aux_sym_6617 b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (h_step_35810 b).trans (le' b)
  have aux_sym_3082 : Δ.f ∈ V.V := (aux_sym_6617 false).1
  have tr := fun b => (mv _).1 (aux_sym_6617 b)
  have ex : ∀ b, (if b = true then (V.aux_sym_27 Δ.f)⁻¹ else V.aux_sym_27 Δ.f) = V.aux_sym_27 (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.aux_eq_lem_11444 (V.aux_iff_lem_786.1 (aux_ne_zero_lem_1015 (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.φ = Δ.φ b ∧ c.aux_sym_8606 W.toSubring Q ∧ c.z ∈ aux_sym_2147 W.toSubring (Δ.φ b) ∧
      aux_sym_2147 W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.aux_decl_873 W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := aux_sym_10448 b c m
    exact ⟨(g'.aux_sym_7565 b c m).1, (g'.aux_sym_7565 b c m).2.1, can b ▸ (g'.aux_sym_7565 b c m).2.2.1, can b ▸ lc g' m,
      a, aux_lem_3770 aux_sym_7208 subset_rfl ha, a', aux_lem_3770 aux_sym_7208 subset_rfl ha', e⟩
  have h_step_731 : ∀ b P, P.1 (V.aux_sym_27 (Δ.φ b)) ≤ 1 → aux_sym_2147 W.toSubring (Δ.φ b) ≤ (AuxNs364.ring ⟨V, P⟩).toSubring :=
    fun b P l => aux_lem_18066 (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(aux_sym_6617 b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion aux_sym_7208), fun b => ringHomSubringDef_10 V (le b), V.aux_sym_27 Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O aux_sym_8600 aux_sym_10896 aux_sym_7136 aux_sym_8180 h1 => ?_⟩⟩
  · rw [eq_of_subring_lem_2]; exact V.aux_sym_4371 ⟨a, aux_sym_7208 a.2⟩
  · rw [eq_of_subring_lem_2, eq_of_subring_lem_2, e, V.aux_sym_6601 (le _ y'.2) (pow_mem aux_sym_3082 n), V.aux_eq_lem_5221 aux_sym_3082]
  · rw [ex]
    refine le_antisymm (aux_lem_7105.2 ⟨fun a m => of_subring_lem_8 (alg_hom_mem_of_subring_lem m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [eq_of_subring_lem_2]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (h_step_731 b P l (h_step_35810 b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := aux_lem_415 V h hW (aux_sym_6617 b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (ringHomSubringDef_10 V (le b)))).comap
          (residue V.V)).map V.V.subtype := aux_lem_7105.2 ⟨fun a m => ⟨V.aux_sym_362 ⟨a, m⟩,
            alg_hom_mem_of_subring_lem (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (aux_sym_6336 m)⟩, aux_sym_6336 ⟨⟨y, aux_sym_6336 m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.aux_eq_lem_15568 y' ▸ m'
  · let _ := (Subring.inclusion aux_sym_7208).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion aux_sym_7208)).toAlgebra
    obtain ⟨e, he⟩ := aux_sym_10091 R W.toSubring g aux_sym_7208 (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.aux_sym_4371 ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, eq_of_subring_lem_2]
  · obtain ⟨h_step_34247, gc, aux_sym_3952, l, -⟩ := ch b c m
    rw [ex] at aux_sym_8180
    rw [eq_of_subring_lem_2] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, aux_sym_10896] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.aux_lem_5454 (aux_sym_10896 ▸ le b a.2), AuxStruct121.aux_decl_124] at l
        cases e : c.aux_sym_6215 with
        | none => simp [e] at l
        | some j => rw [e, h_step_34247] at l; exact l.not_ge ((aux_sym_6617 b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (aux_ne_zero_lem_946 P))] at this
        exact this.not_gt (aux_lt_lem_1171 P)
    obtain ⟨P, hP⟩ := aux_lem_11728 O top aux_sym_7136
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨aux_sym_1303, hU⟩ := hb' ⟨V, P⟩
    have := aux_decl_288 h hW g.tr (by rw [h_step_34247]; cases b <;> simp [aux_sym_2482.φ]) gc (h_step_34247 ▸ aux_sym_3952) (h_step_34247 ▸ l) aux_sym_1303
      (h_step_34247 ▸ (hU _).2.1.2 ⟨(aux_sym_6617 b).1, aux_sym_8180⟩) (aux_sym_8600 ▸ (aux_iff_lem_231 _ (h_step_731 b P aux_sym_8180 (h_step_35810 b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← aux_sym_10896, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := aux_sym_360.aux_eq_lem_13716 fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end aux_sym_5167.AuxNs99
