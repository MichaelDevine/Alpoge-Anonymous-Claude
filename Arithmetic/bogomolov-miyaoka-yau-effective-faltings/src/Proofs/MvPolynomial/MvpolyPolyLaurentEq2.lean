import Proofs.MvPolynomial.MvpolyPolyLaurent5
import Proofs.MvPolynomial.MvpolyPolyLaurent

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxStruct209)
open AuxNs5282 (aux_decl_124 AuxNs3650 shift)

private theorem sum_eq_lem_552 (pl : aux_decl_999) {R : Type} [CommRing R] {g : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91)
    {p : ℕ → R} (hp : aux_decl_954 C p) (k : ℕ) (a : Fin k → R) :
    aux_sym_42 p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [AuxNs5282.laurent_eq_of_subalgebra_lem, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem of_alg_hom_complex_lem_20 {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : AuxNs1909 k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : aux_decl_124 u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [aux_decl_124, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [AuxNs1909.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem aux_lem_6005 : auxDef_12376 := by
  intro e aux_sym_8806 g n k d P S G M a a' hk hg hd hM h_step_1308 ha ha'
  classical
  let C : P → AuxStruct209 ℂ g := fun p => (M p).toAuxStruct209
  obtain ⟨w, hw₁, hw₂, h_step_37703, hw⟩ := e.aux_sym_6335 g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => h_step_1308 (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => aux_sym_42 ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => aux_sym_42 ((M p).val i) (shift (C p) (k + 1) (a' p))
  have aux_sym_1515 : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => h_step_1308 (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      sum_eq_lem_552 e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (aux_sym_1515 i j)
    convert S.add_mem (aux_sym_1515 i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      sum_eq_lem_552 e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (aux_sym_1515 i j)
    convert S.add_mem (aux_sym_1515 i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → AuxNs3673 k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := aux_sym_8806 k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (AuxStruct7 k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (AuxStruct7 k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, h_step_37703⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (aux_decl_332 (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have h_step_12434 : (C p).AuxNs91 := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.fld_1119.aux_lem_3381 h_step_12434 hg (a p)
  obtain ⟨f, hf, -⟩ := e.fld_1119.aux_lem_3381 h_step_12434 (hg.trans k.le_succ) (a' p)
  have aux_sym_7039 : AuxNs3650 φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have aux_sym_5102 : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) h_step_12434).2 _ ((hM p).1.2 i)
    have h := of_alg_hom_complex_lem_20 (w p) φ f χ aux_sym_7039.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have h_step_52168 : (w p).aux_sym_8606 ↔ (aux_decl_332 (w p).2).Separable :=
    ⟨fun h => h.2, (e.aux_sym_2261 (C p).ring g k d φ f (w p) (e.aux_sym_4016.1 g (C p) h_step_12434) hk aux_sym_7039).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun aux_sym_6589 => ?_, fun aux_sym_6589 => ?_⟩, ?_, fun i => ⟨aux_sym_5102 i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := aux_sym_6589
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst aux_sym_6589
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← AuxNs5282.iff_of_complex_lem_90, ← h_step_52168]
    simp only [AuxNs3673.aux_sym_8606, u, AuxNs1909.aux_sym_5632, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, aux_sym_5102 i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
