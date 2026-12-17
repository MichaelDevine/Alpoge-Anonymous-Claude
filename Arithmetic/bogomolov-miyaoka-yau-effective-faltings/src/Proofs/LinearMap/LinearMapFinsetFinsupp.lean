import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace LinearMapFinsetNs

variable {L : Type} [Field L] (S : AuxNs5357 L)

theorem aux_lem_3877 (g : ∀ i, aux_sym_9762 L (S.K i) × ℕ → L) (h : ∀ i, (Function.support (g i)).Finite) :
    (Function.support fun x : S.aux_sym_10325 × ℕ => g x.1.1 (x.1.2, x.2)).Finite := by
  refine (Set.finite_iUnion fun i => (h i).image fun p => ((⟨i, p.1⟩ : S.aux_sym_10325), p.2)).subset ?_
  rintro ⟨⟨i, P⟩, m⟩ hx
  exact Set.mem_iUnion.2 ⟨i, ⟨(P, m), hx, rfl⟩⟩

def aux_decl_284 (i : S.ι) (v : S.aux_sym_10325 × ℕ →₀ L) : aux_sym_9762 L (S.K i) × ℕ →₀ L :=
  Finsupp.comapDomain (fun p : aux_sym_9762 L (S.K i) × ℕ => ((⟨i, p.1⟩ : S.aux_sym_10325), p.2)) v
    (fun a _ b _ h => by simp_all [Prod.ext_iff])

end LinearMapFinsetNs

open LinearMapFinsetNs in
theorem aux_lem_21544 : auxDef_12834 := by
  intro hcs L _ S n z hz
  have h := fun i => hcs L (S.K i) (S.X i) n (fun P => z ⟨i, P⟩) (fun P => hz ⟨i, P⟩)
  choose Y hc hG aux_sym_10215 hT using h
  let Z : aux_sym_10109 L (∀ i, S.K i) S.aux_sym_10325 :=
    { c := fun β j => (Y β.1).c β.2 j ∘ₗ LinearMap.proj β.1
      t := fun β j => Pi.single β.1 ((Y β.1).t β.2 j)
      fin := fun f => aux_lem_3877 S (fun i p => (Y i).c p.1 (aux_sym_6568 p.2) (f i)) fun i => (Y i).fin (f i)
      dual := fun β i j => by simpa using (Y β.1).dual β.2 i j }
  have aux_sym_5944 : ∀ β j f, Z.c β j f = (Y β.1).c β.2 j (f β.1) := fun _ _ _ => rfl
  have h_step_45590 : ∀ β i f, Z.G β i f ↔ (Y β.1).G β.2 i (f β.1) := fun _ _ _ => Iff.rfl
  refine ⟨Z, fun β i q => hc β.1 β.2 i (q β.1), fun β i q => (h_step_45590 β i q).trans (hG β.1 β.2 i (q β.1)),
    fun Q v => ?_, fun f => ?_⟩
  · choose q hq using fun i => aux_sym_10215 i (Q i) (aux_decl_284 S i v)
    exact ⟨q, fun ⟨⟨i, P⟩, m⟩ hy => hq i (P, m) hy⟩
  · choose T aux_sym_9572 aux_sym_10464 using fun i => hT i (f i)
    choose D N hB using fun i => (aux_sym_10464 i).aux_sym_2265
    refine ⟨LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i, fun q => funext fun i => aux_sym_9572 i (q i), ?_⟩
    refine ⟨⟨Finset.univ.sigma D, Finset.univ.sup N, fun β i g hg => ?_, fun β hβ g hg => ?_⟩,
      fun β j l => ?_, aux_lem_3877 S _ fun i => (aux_sym_10464 i).fin⟩
    · have hle : N β.1 ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      intro l hl
      exact (hB β.1).1 β.2 i (g β.1) hg l (by omega)
    · exact (hB β.1).2 β.2 (by simpa using hβ) (g β.1) hg
    · obtain ⟨i, P⟩ := β
      have ht : Z.t ⟨i, P⟩ l i = (Y i).t P l := by simp [Z]
      simpa [aux_sym_10109.m, aux_sym_5944, ht] using (aux_sym_10464 i).entry P j l

end aux_sym_5167.AuxNs6291.AuxNs253
