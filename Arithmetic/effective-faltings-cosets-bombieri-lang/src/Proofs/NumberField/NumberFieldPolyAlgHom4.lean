module
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.Scheme.SchemeSheafNumberField2

noncomputable section

namespace aux_sym_5167.AuxNs416.AuxNs4967
open AlgebraicGeometry aux_sym_5167.V.aux_sym_956 AuxNs4790 Cardinal

variable {k : Type} [Field k] (V : AuxNs4306 k)

private def auxDef_7722 (x : V.X) : Fin (V.M + 1) := (V.fld_1630 x).choose

private theorem aux_mem_lem_2718 (x : V.X) : x ∈ (V.aux_sym_7565 (auxDef_7722 V x)).1 :=
  (V.fld_1630 x).choose_spec

private theorem aux_lem_13165 {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.aux_sym_7565 a).1)
    (hb : x ∈ (V.aux_sym_7565 b).1) :
    AuxNs4790.AuxNs5534 (V := auxDef_13438 V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.aux_sym_10820 a) (V.aux_sym_10820 b), (V.aux_sym_5640 b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.aux_sym_5640 a x).1 ha b

private def aux_sym_4197 : (auxDef_13438 V).AuxNs84 where
  eqn x := V.coord 0 / V.coord (auxDef_7722 V x)
  locally x := ⟨(V.aux_sym_7565 (auxDef_7722 V x)).1, aux_mem_lem_2718 V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.aux_sym_10820 0)]
    exact aux_lem_13165 V (aux_mem_lem_2718 V y) hy⟩

private theorem aux_lem_20879 : auxDef_13500 V (aux_sym_4197 V) := by
  intro b x hx
  change AuxNs4790.AuxNs5534 (V := auxDef_13438 V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (auxDef_7722 V x)))
  rw [div_div_div_cancel_left' _ _ (V.aux_sym_10820 0)]
  exact aux_lem_13165 V (aux_mem_lem_2718 V x) hx

private theorem aux_lem_29792 (i : Fin (V.M + 1)) :
    (aux_sym_4197 V).AuxNs6166 1 (V.coord i / V.coord 0) := by
  intro x
  change AuxNs1037 x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (auxDef_7722 V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.aux_sym_10820 0)]
  exact (V.aux_sym_5640 _ x).1 (aux_mem_lem_2718 V x) i

private theorem aux_mem_lem_830 : genericPoint V.X ∈ (V.aux_sym_7565 0).1 :=
  (V.aux_sym_5640 0 _).2 fun _ => aux_sym_8540 _

private theorem aux_lem_146 (hS : AuxNs1423) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (auxDef_13438 V) (V.aux_sym_7565 0) (genericPoint V.X) f
    (aux_mem_lem_830 V) (aux_sym_8540 f)
  have ha' := (V.aux_sym_7518 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.aux_sym_7518 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem aux_lem_8703 [NumberField k] (hS : AuxNs1423)
    (hA : auxDef_8338) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := aux_lem_146 V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (auxDef_13438 V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := aux_sym_1270 (e l).2
  exact ⟨i, hi.symm⟩

private theorem exists_of_number_field_lem_2 [NumberField k] (hS : AuxNs1423) (hA : auxDef_8338) :
    ∃ σ, (aux_sym_4197 V).auxDef_3255 1 σ := by
  obtain ⟨τ, hτ, h_step_52148⟩ := aux_lem_8703 V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := aux_lem_29792 V 0
      rwa [div_self (V.aux_sym_10820 0)] at h
    · obtain ⟨i, hi⟩ := h_step_52148 j
      simpa [hi] using aux_lem_29792 V i
  · convert hτ using 1
    funext l
    simp

end aux_sym_5167.AuxNs416.AuxNs4967

namespace aux_sym_5167.AuxNs416

public theorem aux_lem_8357 : AuxNs4967 := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := AuxNs4967.exists_of_number_field_lem_2 V hS hA
  exact ⟨AuxNs4967.aux_sym_4197 V, AuxNs4967.aux_lem_20879 V,
    hB k (auxDef_13438 V) _ 1 σ hσ⟩

end aux_sym_5167.AuxNs416
