import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs2282

variable {L : Type} [Field L] (S : MatrixLinearNs2202 L)

theorem supp_eq_lem_10 (g : ∀ i, Place L (S.K i) × ℕ → L) (h : ∀ i, (Function.support (g i)).Finite) :
    (Function.support fun x : S.CoreArithmeticNs3758 × ℕ => g x.1.1 (x.1.2, x.2)).Finite := by
  refine (Set.finite_iUnion fun i => (h i).image fun p => ((⟨i, p.1⟩ : S.CoreArithmeticNs3758), p.2)).subset ?_
  rintro ⟨⟨i, P⟩, m⟩ hx
  exact Set.mem_iUnion.2 ⟨i, ⟨(P, m), hx, rfl⟩⟩

def wittSubspaceDef_24 (i : S.ι) (v : S.CoreArithmeticNs3758 × ℕ →₀ L) : Place L (S.K i) × ℕ →₀ L :=
  Finsupp.comapDomain (fun p : Place L (S.K i) × ℕ => ((⟨i, p.1⟩ : S.CoreArithmeticNs3758), p.2)) v
    (fun a _ b _ h => by simp_all [Prod.ext_iff])

end CoreArithmeticNs2282

open CoreArithmeticNs2282 in
theorem core_arithmetic_eq_lem_16628 : IsMatrixLinearEqPred1812 := by
  intro hcs L _ S n z hz
  have h := fun i => hcs L (S.K i) (S.X i) n (fun P => z ⟨i, P⟩) (fun P => hz ⟨i, P⟩)
  choose Y hc hG mvpoly_poly_log_height_exists_lem_14 hT using h
  let Z : WittSubspaceNs1120 L (∀ i, S.K i) S.CoreArithmeticNs3758 :=
    { c := fun β j => (Y β.1).c β.2 j ∘ₗ LinearMap.proj β.1
      t := fun β j => Pi.single β.1 ((Y β.1).t β.2 j)
      fin := fun f => supp_eq_lem_10 S (fun i p => (Y i).c p.1 (matrix_linear_eq_lem_8260 p.2) (f i)) fun i => (Y i).fin (f i)
      dual := fun β i j => by simpa using (Y β.1).dual β.2 i j }
  have IsConvexMeasureExistsPred82 : ∀ β j f, Z.c β j f = (Y β.1).c β.2 j (f β.1) := fun _ _ _ => rfl
  have h_le_hyp_12694 : ∀ β i f, Z.G β i f ↔ (Y β.1).G β.2 i (f β.1) := fun _ _ _ => Iff.rfl
  refine ⟨Z, fun β i q => hc β.1 β.2 i (q β.1), fun β i q => (h_le_hyp_12694 β i q).trans (hG β.1 β.2 i (q β.1)),
    fun Q v => ?_, fun f => ?_⟩
  · choose q hq using fun i => mvpoly_poly_log_height_exists_lem_14 i (Q i) (wittSubspaceDef_24 S i v)
    exact ⟨q, fun ⟨⟨i, P⟩, m⟩ hy => hq i (P, m) hy⟩
  · choose T val_fld_5822 val_fld_6406 using fun i => hT i (f i)
    choose D N hB using fun i => (val_fld_6406 i).zmod_eq_of_measurable_lem_2
    refine ⟨LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i, fun q => funext fun i => val_fld_5822 i (q i), ?_⟩
    refine ⟨⟨Finset.univ.sigma D, Finset.univ.sup N, fun β i g hg => ?_, fun β hβ g hg => ?_⟩,
      fun β j l => ?_, supp_eq_lem_10 S _ fun i => (val_fld_6406 i).fin⟩
    · have hle : N β.1 ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      intro l hl
      exact (hB β.1).1 β.2 i (g β.1) hg l (by omega)
    · exact (hB β.1).2 β.2 (by simpa using hβ) (g β.1) hg
    · obtain ⟨i, P⟩ := β
      have ht : Z.t ⟨i, P⟩ l i = (Y i).t P l := by simp [Z]
      simpa [WittSubspaceNs1120.m, IsConvexMeasureExistsPred82, ht] using (val_fld_6406 i).entry P j l

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
