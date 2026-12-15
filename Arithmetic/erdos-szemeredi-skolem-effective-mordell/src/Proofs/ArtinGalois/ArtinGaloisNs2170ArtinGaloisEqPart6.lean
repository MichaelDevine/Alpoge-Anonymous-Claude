module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart4

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_6 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem artin_galois_prop_lem_2114 {x : F} (hx : IsDerivCoeffExistsPred2 k x) :
    have := artin_galois_prop_lem_1954 (k := k) hx
    ∃ e : Option k ≃ CoreArithmeticNs226 k k⟮x⟯, ∀ (c : k) (b : CoreArithmeticNs226 k k⟮x⟯),
      b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := artin_galois_prop_lem_1954 (k := k) hx
  obtain ⟨e, -, he⟩ := artin_galois_eq_lem_5590 (artin_galois_eq_lem_6 (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← supp_eq_lem_4, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem artin_galois_prop_lem_1032 {x : F} (hx : IsDerivCoeffExistsPred2 k x) :
    have := artin_galois_prop_lem_1954 (k := k) hx
    ∃ e : Option k ≃ CoreArithmeticNs226 k k⟮x⟯, ∀ (c : k) (b : CoreArithmeticNs226 k k⟮x⟯),
      (b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := artin_galois_prop_lem_1954 (k := k) hx
  obtain ⟨e, he⟩ := artin_galois_prop_lem_2114 hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x)
include hx

theorem artin_galois_prop_lem_528 :
    have := artin_galois_prop_lem_1954 (k := k) hx
    ∃! b : CoreArithmeticNs226 k k⟮x⟯, b.nat_deg_exists_lem (AdjoinSimple.gen k x) < 0 ∧ b.nat_deg_exists_lem (AdjoinSimple.gen k x) = -1 := by
  have := artin_galois_prop_lem_1954 (k := k) hx
  obtain ⟨e, he⟩ := artin_galois_prop_lem_1032 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem artin_galois_prop_lem_2570 (Q : CoreArithmeticNs226 k F) :
    have := artin_galois_prop_lem_1954 (k := k) hx
    haveI : Nonempty (CoreArithmeticNs226 k k⟮x⟯) := inferInstance
    ∀ b : CoreArithmeticNs226 k k⟮x⟯, b.nat_deg_exists_lem (AdjoinSimple.gen k x) < 0 →
      ((artinGaloisDef_588 x).tensor_liouville_le_lem_2 Q = b ↔ Q.nat_deg_exists_lem x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := artin_galois_prop_lem_1032 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (artinGaloisDef_588 x).artin_galois_iff_lem_626 Q (AdjoinSimple.gen k x)
  have hp := (artinGaloisDef_588 x).polynomial_rings_lt_lem_40 Q
  change Q.nat_deg_exists_lem x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem artin_galois_prop_lem_890 (c : k) :
    have := artin_galois_prop_lem_1954 (k := k) hx
    ∃! b : CoreArithmeticNs226 k k⟮x⟯, 0 < b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := artin_galois_prop_lem_1954 (k := k) hx
  obtain ⟨e, he⟩ := artin_galois_prop_lem_1032 hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem artin_galois_iff_lem_360 (c : k) (Q : CoreArithmeticNs226 k F) :
    have := artin_galois_prop_lem_1954 (k := k) hx
    haveI : Nonempty (CoreArithmeticNs226 k k⟮x⟯) := inferInstance
    ∀ b : CoreArithmeticNs226 k k⟮x⟯, 0 < b.nat_deg_exists_lem (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((artinGaloisDef_588 x).tensor_liouville_le_lem_2 Q = b ↔ 0 < Q.nat_deg_exists_lem (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := artin_galois_prop_lem_1032 hx
  have h := he c
  have hm := (artinGaloisDef_588 x).artin_galois_iff_lem_626 Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (artinGaloisDef_588 x).polynomial_rings_lt_lem_40 Q
  have hφ : (artinGaloisDef_588 x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end ArtinGaloisNs2170
