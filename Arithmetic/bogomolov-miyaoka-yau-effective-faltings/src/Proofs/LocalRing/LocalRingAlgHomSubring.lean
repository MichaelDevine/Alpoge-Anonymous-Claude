import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99.AuxNs3699
open aux_sym_6463.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def aux_sym_378 (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, subringDef_37 O (aux_sym_378 x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem aux_iff_lem_1376 {U : ValuationSubring L} : subringDef_37 U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem aux_lem_17327 {O O' : Subring L} (h : O ≤ O') (u : subringDef_37 O y) : subringDef_37 O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => aux_lem_17327 h

theorem aux_sym_2100 (h : aux_sym_378 x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [aux_sym_378, div_ne_zero_iff] using h

theorem aux_sym_441 (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    aux_sym_378 x t e' = aux_sym_378 x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [aux_sym_378, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem aux_lem_3702 {U V : ValuationSubring L} (hU : AuxNs4698 W U) (hV : AuxNs4698 W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : subringDef_37 V.toSubring (aux_sym_378 x t e)) (h2 : subringDef_37 U.toSubring (aux_sym_378 x t e')) :
    subringDef_37 U.toSubring (aux_sym_378 x t e) := by
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_2100 h1.1
  have aux_sym_1186 := (aux_sym_2100 h2.1).2
  have c1 : algebraMap K L (e' / e) = aux_sym_378 x t e * (aux_sym_378 x t e')⁻¹ := by
    simp only [aux_sym_378, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (aux_sym_378 x t e)⁻¹ * aux_sym_378 x t e' := by
    simp only [aux_sym_378, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem aux_lem_6731 {V : ValuationSubring L} (h : AuxNs3684 K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem aux_ne_zero_lem_1098 {V : ValuationSubring L} (h : AuxNs3684 K V (aux_sym_378 x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (aux_sym_2100 (aux_iff_lem_1376.2 (aux_lem_6731 h)).1).2

theorem aux_sym_3533 {V : ValuationSubring L} (hV : AuxNs4698 W V) (h : AuxNs3684 K V (aux_sym_378 x a e)) (m : aux_sym_378 x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := aux_ne_zero_lem_1098 h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : aux_sym_378 x t e' = (aux_sym_378 x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [aux_sym_378, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [aux_sym_441 x a t e0 e', add_sub_cancel_left] at this

theorem alg_hom_mem_lem_27 (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ aux_decl_367 W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ aux_sym_2147 W.toSubring φ := fun φ z hz =>
    iff_of_subring_lem_4.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (alg_hom_mem_of_subring_lem ha)⟩

variable [IsAlgClosed K] [aux_sym_6047 K L]

omit [IsAlgClosed K] [aux_sym_6047 K L] in
theorem aux_eq_lem_13886 (Q : aux_sym_360 K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (aux_sym_378 x t e) = 1 := by
  rw [aux_sym_378, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (alg_hom_le_lem_19 Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.aux_sym_4299 c]

theorem aux_lem_28257 (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (aux_sym_360 K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : aux_sym_360 K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (aux_lem_6398 hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.aux_eq_zero_lem_1553 id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : AuxStruct125) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem aux_lem_21301 (b : AuxNs364 L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem aux_iff_lem_1195 (b : AuxNs364 L W) (hy : b.1.V.valuation y = 1) :
    subringDef_37 b.ring.toSubring y ↔ b.2.1 (b.1.aux_sym_27 y) = 1 := by
  obtain ⟨-, aux_sym_5336, aux_sym_5555⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [aux_iff_lem_1376, eq_iff_le_not_lt, eq_iff_le_not_lt, aux_sym_5555, ValuationSubring.valuation_le_one_iff, aux_sym_5336]
  simp only [m, true_and]

theorem aux_lem_4866 (hx : Transcendental K x) (V : AuxNs5 L W) (t : K) : ∃ e, V.V.valuation (aux_sym_378 x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [aux_sym_378, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => alg_hom_iff_lem_7.1 hx ⟨t, c.symm⟩))]

theorem finset_iff_lem_8 (hx : Transcendental K x) (T : Finset K) (V : AuxNs5 L W) :
    ∃ S : Finset (aux_sym_360 (ResidueField W) V.auxDef_206), ∀ P, P ∈ S ↔ ¬ Flat x T (AuxNs364.ring ⟨V, P⟩).toSubring := by
  obtain ⟨aux_sym_7635, -, aux_sym_4725, -⟩ := h.basic K L W hq
  have aux_sym_5959 := (aux_sym_4725 V).1
  choose e he using aux_lem_4866 h hq hx V
  have : {P : aux_sym_360 (ResidueField W) V.auxDef_206 | ¬ Flat x T (AuxNs364.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => aux_lem_573 (k := ResidueField W) (V.aux_iff_lem_786.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (aux_iff_lem_1195 h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem aux_lem_23638 (b : AuxNs364 L W) (ht : t ∈ T) (h1 : b.1.V.valuation (aux_sym_378 x t e) = 1)
    (h2 : b.2.1 (b.1.aux_sym_27 (aux_sym_378 x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((aux_iff_lem_1195 h hq b h1).1
    (aux_lem_3702 ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (aux_lem_21301 h hq b) (aux_iff_lem_1376.2 h1) u))

theorem aux_lem_9335 (hT : T.Nonempty) (Q : aux_sym_360 K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (aux_sym_4787 W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, aux_sym_8753⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 aux_sym_8753).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [aux_sym_378, map_div₀, Q.2.2 e ((map_ne_zero _).1 (aux_sym_2100 u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (alg_hom_le_lem_19 Q t))
  exact (Q.aux_lem_12156 le).ne (one _ (hQ.resolve_left le.not_gt))

theorem aux_lem_13721 (hf : Transcendental K f) (b : AuxNs364 L W) (ha : a ∈ T) (hm : AuxNs3684 K b.1.V (aux_sym_378 x a e))
    (ho : aux_sym_378 x a e ∈ b.aux_decl_367 f ∨ (aux_sym_378 x a e)⁻¹ ∈ b.aux_decl_367 f) (c : Flat x T b.ring.toSubring) : Flat x T (b.aux_decl_367 f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.fld_2605 K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := aux_iff_lem_1376.1 (aux_lem_3702 hb b.1.above (aux_lem_21301 h hq b) (aux_iff_lem_1376.2 (aux_lem_6731 hm)) u₀)
  have z : aux_sym_378 x a e ∈ b.aux_decl_367 f := ho.elim id fun i => by
    simpa only [inv_inv, AuxNs364.aux_decl_367] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := aux_sym_3533 b.1.above hm (aux_lem_21301 h hq b u'.2.1)
  have m : aux_sym_378 x t e' ∈ b.aux_decl_367 f := by
    rw [aux_sym_441 x a t (aux_ne_zero_lem_1098 hm) e']
    exact add_mem (mul_mem z (alg_hom_mem_lem_27 _ g1)) (alg_hom_mem_lem_27 _ g2)
  exact ⟨e', u'.1, m, k _ m (aux_iff_lem_1376.1 u')⟩

theorem aux_lem_33032 (hx : Transcendental K x) (hf : Transcendental K f) (b : AuxNs364 L W)
    (h1 : ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b'.aux_decl_367 f = b.aux_decl_367 f → b' = b)
    (h2 : ∀ Q : aux_sym_360 K L, aux_decl_367 W f (aux_sym_4787 W Q) = b.aux_decl_367 f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.fld_2605 K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := aux_lem_4866 h hq hx b.1 t
  have u := aux_iff_lem_1376.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (aux_sym_2100 u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (aux_eq_lem_13886 Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, aux_eq_lem_13886 Q (h2 Q a) ht e0, inv_one]

end aux_sym_5167.AuxNs99.AuxNs3699
