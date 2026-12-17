import Proofs.General.AuxDefs6
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646

namespace AuxNs5415
variable {s N d : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

theorem aux_sym_1604 (O : ValuationSubring K) {x : K} : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by rw [h, inv_one]⟩, fun ⟨a, b, c⟩ => le_antisymm b ?_⟩
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))).1 c

theorem aux_sym_7269 (O : ValuationSubring K) {F : aux_sym_6570 s N K} (h : F ≠ 0) :
    ∃ α, F.coeff α ≠ 0 ∧ ∀ β, (C (F.coeff α)⁻¹ * F).coeff β ∈ O := by
  obtain ⟨α, m, e⟩ := F.support.exists_max_image (fun α => O.valuation (F.coeff α)) (support_nonempty.2 h)
  have z := mem_support_iff.1 m
  refine ⟨α, z, fun β => ?_⟩
  rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 z)), mul_one]
  by_cases b : β ∈ F.support
  · exact e β b
  · simp [notMem_support_iff.1 b]

theorem aux_lem_7105 {J J' : Type} {G : J → aux_sym_123 N A} {G' : J' → aux_sym_123 N A}
    (h : Submodule.span A (Set.range G) ≤ Submodule.span A (Set.range G')) : gen G ≤ gen G' :=
  Ideal.span_le.2 fun _ m => Submodule.span_subset_span A (aux_sym_123 N A) _ (h (Submodule.subset_span m))

theorem comap_eq_of_ideal_ring_hom_lem_2 (k : idealRingHomEvalDef_2) (ψ : A →+* B) {I : Ideal (aux_sym_123 N B)} (h : aux_decl_279 I = I) :
    aux_decl_279 (I.comap (map ψ)) = I.comap (map ψ) :=
  le_antisymm (fun f m => Ideal.mem_comap.2 (h.le fun l => (m l).imp fun e p => by
    simpa using Ideal.mem_comap.1 p)) (k N A _).1

theorem eq_of_ring_hom_lem_275 (k : submoduleCoeffDef_2) (ψ : A →+* B) (F : aux_sym_6570 s N A) : gen (aux_sym_6351 d (map ψ F)) = (gen (aux_sym_6351 d F)).map (map ψ) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  have : aux_sym_6351 d (map ψ F) = map ψ ∘ aux_sym_6351 d F := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [h, Function.comp_apply, coeff_map, coeff_map, h]
  rw [this, gen, gen, Ideal.map_span, Set.range_comp]

theorem aux_lem_11216 (k : submoduleCoeffDef_2) (u : A) (F : aux_sym_6570 s N A) : gen (aux_sym_6351 d (C u * F)) ≤ gen (aux_sym_6351 d F) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun β => ?_)
  have : aux_sym_6351 d (C u * F) β = C u * aux_sym_6351 d F β := MvPolynomial.ext _ _ fun α => by rw [h, coeff_C_mul, coeff_C_mul, h]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)

theorem aux_eq_lem_1530 (k : AuxStruct206) {F : aux_sym_6570 s N A} (h : auxDef_4469 d F) (u : Aˣ) (g : GL (Fin N) A) :
    aux_sym_407 d (C (u : A) * aux_sym_6299 g.val F) = move g (aux_sym_407 d F) := by
  have a : gen (aux_sym_6351 d (C (u : A) * aux_sym_6299 g.val F)) = gen (aux_sym_6351 d (aux_sym_6299 g.val F)) := le_antisymm (aux_lem_11216 k.aux_sym_6351 _ _) (by
    have := aux_lem_11216 (d := d) k.aux_sym_6351 (u⁻¹ : Aˣ).val (C (u : A) * aux_sym_6299 g.val F)
    rwa [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at this)
  have b := ((k.aux_sym_6351 s N d).2 A F h).2.1 g
  have c := k.move N A (gen (aux_sym_6351 d F)) g
  rw [aux_sym_407, aux_sym_407, a, le_antisymm (aux_lem_7105 b.le) (aux_lem_7105 b.ge), c.2.2.2.2.1, c.2.2.2.1]

theorem lift (O : ValuationSubring K) (g : GL (Fin N) K) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) :
    ∃ g₀ : GL (Fin N) O, g₀.val.map O.subtype = g.val := by
  have e : ∀ (a b : Matrix (Fin N) (Fin N) O), a.map O.subtype * b.map O.subtype = 1 → a * b = 1 := fun a b p =>
    Matrix.map_injective (f := O.subtype) Subtype.val_injective (by
      show (a * b).map O.subtype = (1 : Matrix (Fin N) (Fin N) O).map O.subtype
      rw [Matrix.map_mul, p, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, e _ _ g.mul_inv, e _ _ g.inv_mul⟩, rfl⟩

theorem aux_lem_329 (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A) (f : aux_sym_123 N A) :
    map ψ (subst g f) = subst (g.map ψ) (map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q a b => simp only [subst, map_add] at a b ⊢; rw [a, b]
  | mul_X p i a => simp only [subst, map_mul] at a ⊢; rw [a]; simp

theorem comap_eq_of_ideal_ring_hom_lem (k : matrixIdealRingHomDef_3) (ψ : A →+* B) (g₀ : GL (Fin N) A) (g : GL (Fin N) B) (e : g₀.val.map ψ = g.val)
    (I : Ideal (aux_sym_123 N B)) : (move g I).comap (map ψ) = move g₀ (I.comap (map ψ)) := by
  have a : move g₀⁻¹ ((move g I).comap (map ψ)) = I.comap (map ψ) := Ideal.ext fun f => by
    rw [← (k N A _ g₀).2.1, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1, Ideal.mem_comap, Ideal.mem_comap, aux_lem_329, e,
      (k N B I g).2.1]
  rw [← a, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1]

end AuxNs5415

open AuxNs5415 in
theorem aux_lem_30187 : AuxStruct206 → idealLocalRingDef_3 → AuxNs101 → algHomComapDef := by
  intro k aux_sym_1354 aux_sym_9845 s N n d a b K _ O F mu
  have aux_sym_9323 : ∀ (L : Type) [Field L] (G : aux_sym_6570 s N L), aux_decl_279 (aux_sym_407 d G) = aux_sym_407 d G := fun L _ G => (k.sat N L _).2.1
  refine ⟨fun z => ⟨?_, fun m => ⟨⟨fun _ => trivial, ?_⟩, ?_⟩⟩, aux_eq_lem_1530 k mu, fun ⟨⟨p1, α, p2⟩, m⟩ =>
    ⟨⟨⟨p1, α, p2⟩, _, ?_, aux_sym_1354 N n d a b O _ m fun u f u0 h => ?_, m.canonical⟩, fun u g u1 h => ?_, fun L _ _ O' e => ?_⟩⟩
  · obtain ⟨α, q, r⟩ := aux_sym_7269 O z
    exact ⟨Units.mk0 _ (inv_ne_zero q), r, α, by rw [Units.val_mk0, coeff_C_mul, inv_mul_cancel₀ q, map_one]⟩
  · obtain ⟨α, q, -⟩ := aux_sym_7269 O z
    exact ⟨α, (aux_sym_1604 ⊤).2 ⟨q, trivial, trivial⟩⟩
  · let ψ : K →+* (⊤ : ValuationSubring K) := (RingHom.id K).codRestrict _ fun _ => trivial
    have e : (aux_sym_407 d F).map (map ψ) = (aux_sym_407 d F).comap (map (⊤ : ValuationSubring K).subtype) :=
      le_antisymm (Ideal.map_le_iff_le_comap.2 fun f q => by
        rw [Ideal.mem_comap, Ideal.mem_comap, map_map, show (⊤ : ValuationSubring K).subtype.comp ψ = RingHom.id K from rfl, map_id]
        exact q) fun f q => by
          have := Ideal.mem_map_of_mem (map ψ) (Ideal.mem_comap.1 q)
          rwa [map_map, show ψ.comp (⊤ : ValuationSubring K).subtype = RingHom.id _ from rfl, map_id] at this
    have := ((k.sat N K _).2.2.2.2.2.2 _ ψ).2.2.2.2 n d a b m
    rwa [e, comap_eq_of_ideal_ring_hom_lem_2 k.sat _ (aux_sym_9323 K F)] at this
  · rw [(aux_sym_9845 N K K O O (RingHom.id O) _ fun _ => rfl).1, aux_sym_9323]
  · rw [Ideal.mem_comap, map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 h
  · obtain ⟨u0, aux_sym_8753, -⟩ := (aux_sym_1604 O).1 u1
    obtain ⟨g₀, e⟩ := lift O g h
    have it := fun G : aux_sym_6570 s N K => (k.aux_sym_6299 s N K G).2.2.2.2.2.2.2.2.1 O.toSubring
    have aux_sym_6869 : ∀ c, aux_sym_6299 (g⁻¹).val (C c * (C u * aux_sym_6299 g.val F)) = C (c * u) * F := fun c => by
      rw [← mul_assoc, ← C_mul, (k.aux_sym_6299 s N K _).2.2.1, (k.aux_sym_6299 s N K _).2.1, Units.mul_inv, (k.aux_sym_6299 s N K _).1]
    have aux_sym_7635 : ∀ β, (C u * aux_sym_6299 g.val F).coeff β ∈ O := fun β => by
      rw [coeff_C_mul]
      exact mul_mem aux_sym_8753 (it F g.val p1 (fun i j => (h i j).1) β)
    refine ⟨⟨aux_sym_7635, ?_⟩, ?_⟩
    · obtain ⟨β, q, r⟩ := aux_sym_7269 O (F := C u * aux_sym_6299 g.val F) fun z => by
        have := aux_sym_6869 1
        rw [z, mul_zero, aux_sym_6299, map_zero, one_mul] at this
        refine ((aux_sym_1604 O).1 p2).1 ?_
        rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 u0)]
        simp
      have := it _ (g⁻¹).val r (fun i j => (h i j).2) α
      rw [aux_sym_6869, coeff_C_mul] at this
      replace this := (O.valuation_le_one_iff _).2 this
      rw [map_mul, map_mul, u1, p2, mul_one, mul_one] at this
      exact ⟨β, (aux_sym_1604 O).2 ⟨q, aux_sym_7635 β, (O.valuation_le_one_iff _).1 this⟩⟩
    · have := aux_eq_lem_1530 k mu (Units.mk0 u u0) g
      rw [Units.val_mk0] at this
      rw [this, comap_eq_of_ideal_ring_hom_lem k.move _ g₀ g e]
      exact (k.fld_939 N n a b O _ g₀).2 d m
  · have up : ∀ x ∈ O, algebraMap K L x ∈ O' := fun x q => ValuationSubring.mem_comap.1 (e.ge q)
    obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := (aux_sym_1604 O).1 p2
    refine ⟨⟨fun β => by rw [coeff_map]; exact up _ (p1 β), α, ?_⟩, ?_⟩
    · rw [coeff_map]
      exact (aux_sym_1604 O').2 ⟨(map_ne_zero _).2 aux_sym_1323, up _ aux_sym_1492, by rw [← map_inv₀]; exact up _ aux_sym_4257⟩
    · let f : O →+* O' := ((algebraMap K L).comp O.subtype).codRestrict O' fun x => up _ x.2
      have e1 : aux_sym_407 d (map (algebraMap K L) F) = (aux_sym_407 d F).map (map (algebraMap K L)) := by
        rw [aux_sym_407, aux_sym_407, eq_of_ring_hom_lem_275 k.aux_sym_6351, (k.field N K L _).2.1]
      have := ((k.sat N O _).2.2.2.2.2.2 _ f).2.2.2.2 n d a b m
      rwa [← (aux_sym_9845 N K L O O' f _ fun _ => rfl).2, ← e1, comap_eq_of_ideal_ring_hom_lem_2 k.sat _ (aux_sym_9323 L _)] at this

end aux_sym_7646
