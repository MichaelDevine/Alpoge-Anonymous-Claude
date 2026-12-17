module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.Measure.MeasureGaloisNumberFieldEq167
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Galois.GaloisNumberFieldLogEqZero2
public import Proofs.Ideal.IdealRingHomZmodEq
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Finset.LogNnrealFinsetEq4
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.MeasureGaloisNs48
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_zero_of_nnreal_lem_7 {K : Type} [Field K] (V : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, aux_sym_1797 → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (aux_sym_4646 V Z t).aux_sym_181 = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.aux_sym_181 = 0) → (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold aux_sym_4646 aux_sym_4518
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [aux_sym_6440.aux_sym_1080, aux_sym_9833.aux_eq_zero_lem_1234 V (hL j), mul_zero]

theorem aux_lem_16000 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (h_step_16836 : AuxNs2909 (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : aux_sym_1974 p ∣ ω) (s : (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + auxDef_7175 p (W α) o) (fun o γ => X γ o) ∧
      AuxNs2970 (fun α o => p.1.ι (s (fun γ => X γ o) α) + auxDef_7175 p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := aux_sym_9833.Field.IdealRingHomNs.ideal_ring_hom_eq_lem_4 (w.aux_decl_33 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, h_step_23585⟩ := aux_sym_3104.1 h_step_16836
  have hE : AuxNs2909 fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hW _
  have h_step_37732 : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    h_step_23585.symm.mono (fun o o' h => by simp only [h]) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _)
  have hS := Indep.aux_sym_4519 hE h_step_37732 fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + auxDef_7175 p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [auxDef_7175, AuxNs1686.algHomDef_175]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _), ?_⟩
  have hF := (aux_iff_lem_1763.1 hS.1).2
  have hc := aux_lem_30452 hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem eq_of_alg_hom_nnreal_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {aux_sym_6369 : aux_sym_788} (hBX : aux_sym_6369.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → aux_sym_1797 → aux_sym_7243 p.1.P)
    (hY : Y = (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) ∨ Y = fun α => auxDef_7175 p (W α)) :
    w.toAuxStruct6.auxDef_6224 p (aux_sym_4646 w.W Y t ⊞₂ aux_sym_6369.top w.W) = aux_sym_4646 (w.A.res p.1.P) Y t ⊞₂ aux_sym_6369.top (w.A.res p.1.P) := by
  have h_step_21675 : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ AuxNs2970 Y := by
    rcases hY with rfl | rfl
    · have := aux_lem_16000 w p hG.fld_1969 hG.dvd fun x α => aux_sym_1850 (w.aux_decl_33 1) (x (pos α))
      simpa only [auxDef_7175, AuxNs1686.algHomDef_175] using this
    · have := aux_lem_16000 w p hG.fld_1969 hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := h_step_21675
  have h_step_22339 : ∀ α, Loc (Y α) := hF.1
  have h_step_10031 : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : aux_sym_6369.top w.W = aux_sym_9505 w.W (fun o α => X (pos α) o) := by
    unfold aux_sym_788.top aux_sym_9505
    rw [hBX]
  have h_step_32622 : aux_sym_6369.top (w.A.res p.1.P) = aux_sym_9505 (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold aux_sym_788.top aux_sym_9505
    rw [hBX]
  rw [htop, h_step_32622, AuxNs1370.aux_eq_lem_13357 w p (aux_sym_9833.Field.AuxNs305.AuxNs3481.aux_lem_23852 w.toAuxStruct6 Y t h_step_22339)
    (eq_zero_of_nnreal_lem_7 w.W h_step_22339 t) h_step_10031 hBX.aux_decl_367, aux_sym_9833.Field.AuxNs305.eq_of_nnreal_lem_132 (w := w) p hF h_step_22339 t]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.MeasureGaloisNs48

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3556
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_alg_hom_nnreal_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {aux_sym_6369 : aux_sym_788} (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → aux_sym_1797 → aux_sym_7243 p.1.P)
    (hY : Y = (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) ∨ Y = fun α => auxDef_7175 p (W α)) :
    w.toAuxStruct6.auxDef_6224 p (aux_sym_4646 w.W Y t ⊞₂ aux_sym_6369.top w.W) = aux_sym_4646 (w.A.res p.1.P) Y t ⊞₂ aux_sym_6369.top (w.A.res p.1.P) :=
  MeasureGaloisNs48.eq_of_alg_hom_nnreal_lem hG hBX t Y hY

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3556
