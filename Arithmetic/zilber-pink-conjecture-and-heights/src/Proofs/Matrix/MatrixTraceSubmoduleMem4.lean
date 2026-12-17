import Proofs.Valuation.ValuationPolyMatrixLe
import Proofs.General.AuxLemmas1477
import Proofs.Valuation.ValuationPolyMatrixEq3
import Proofs.Polynomial.PolyMatrixDet96

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_1065
open Matrix aux_sym_6671.L aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_3065.aux_sym_10729
open Algebra (adjoin)
open W (aux_sym_10233 aux_sym_6682 G)
open aux_sym_2639.R (aux_lem_4604 aux_lem_15541 aux_mem_lem_556)

section
variable {n : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {S H Z : aux_sym_10453 n ℂ} {a b z : aux_sym_3583 n ℂ}
include aux_sym_5952
theorem snd (s : aux_sym_10233 L S) : ∀ x ∈ S, (∀ y ∈ S, aux_sym_5781 L x y = 0) → x = 0 := fun x m h =>
  have := s.aux_sym_9261
  congrArg Subtype.val (aux_sym_115 (F := ℂ) (L := aux_sym_6682 s.1) (M := G L ℂ) (x := ⟨x, m⟩)
    (fun _ k => Subtype.ext (aux_eq_zero_lem_300 aux_sym_5952 (mulVec_injective (funext fun v => (k v).trans (zero_mulVec v).symm)))) fun y =>
    (LieModule.traceForm_apply_apply ..).trans ((congrArg (LinearMap.trace ℂ (aux_sym_3583 n ℂ)) (LinearMap.ext fun v =>
      mulVec_mulVec v (ad L ℂ x) (ad L ℂ y.1))).trans ((trace_toLin'_eq _).trans ((trace_eq_lem_82 x y.1).symm.trans (h _ y.2)))))
variable (d : aux_sym_235 (ad L ℂ a)) (aux_sym_9440 : a ∈ H) (aux_sym_4537 : ∀ b ∈ H, (spectrum ℂ (ad L ℂ b)).ncard ≤ (spectrum ℂ (ad L ℂ a)).ncard)
include d aux_sym_9440 aux_sym_4537
theorem aux_decl_511 (s : aux_sym_10233 L S) (l : S ≤ H) (h : Lie.Sub L H) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : b ∈ S) (k : ad L ℂ a *ᵥ b = 0) :
    ad L ℂ b ∈ adjoin ℂ {ad L ℂ a} := by
  obtain ⟨t, ⟨-, t1⟩, t2, aux_sym_9222⟩ := aux_lem_26208 aux_sym_5952 (I := ⊤) (fun _ _ _ => trivial) d le_top aux_sym_9440 aux_sym_4537 (h a aux_sym_9440) b (Submodule.mem_sup_left (l m)) k
  replace t1 : ad L ℂ t ∈ adjoin ℂ {ad L ℂ a} := t1
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_decl_456 (z := b - t) s.1 (snd aux_sym_5952 s) fun w q => by
    rw [aux_sym_6328, sub_mulVec]; exact sub_mem (s.1 b m w q) (aux_sym_472 t1 N w q)
  obtain rfl := snd aux_sym_5952 s u u1 fun w q => by
    have := (aux_sym_8753 w q).1
    rwa [map_sub, LinearMap.sub_apply, aux_eq_lem_6943, aux_sym_9222 w (Submodule.mem_sup_left (l q)), zero_sub, neg_eq_zero] at this
  rw [sub_zero] at aux_sym_8753
  rwa [sub_eq_zero.1 (aux_eq_zero_lem_1125 aux_sym_5952 (x := b - t) fun y => ?_)]
  obtain ⟨v, v1, v2⟩ := s.aux_eq_zero_lem_1417 (P := ⊤) (Q := LinearMap.ker (aux_sym_5781 L (b - t))) le_top (fun x q w _ => neg_eq_zero.1 (by
    rw [← aux_eq_lem_1869, aux_eq_zero_lem_1820 (aux_sym_8753 x q).2, map_zero, LinearMap.zero_apply])) (m := y) trivial
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at v2
  refine v2.trans (aux_sym_3714 (W := aux_sym_10149 L S) d (fun y q => complex_iff_lem_39.2 fun x r => ?_) (by
    rw [mulVec_sub, k, aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 t1 (aux_sym_6513 a)), sub_self]) (fun y q r => (aux_eq_lem_6943 _ _).trans (aux_eq_zero_lem_2174 (aux_eq_zero_lem_1820 (by
      rw [aux_sym_6328, sub_mulVec, complex_iff_lem_39.1 q b m, aux_eq_zero_lem_175 aux_sym_5952 t1 r, sub_self])) t2)) v (complex_iff_lem_39.2 v1))
  have := complex_iff_lem_39.1 q _ (N x r)
  rwa [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, complex_iff_lem_39.1 q x r, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec] at this
theorem aux_sym_364 (c : ∀ x ∈ Z, ad L ℂ a *ᵥ x = 0 ∧ ∀ y ∈ Z, ad L ℂ x *ᵥ y = 0) (m : z ∈ Z) (aux_sym_9322 : aux_sym_235 (ad L ℂ z))
    (h : ∀ (w w' : aux_sym_3583 n ℂ) (ω ω' : aux_sym_3583 n ℂ →ₗ[ℂ] ℂ), w ≠ 0 → w' ≠ 0 → (∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w) →
      (∀ x ∈ Z, ad L ℂ x *ᵥ w' = ω' x • w') → (∀ x ∈ Z ⊓ H, ω x = ω' x) → ω z = ω' z) : ad L ℂ z ∈ adjoin ℂ {ad L ℂ a} := by
  have t : ∀ (μ ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ∃ w, ∃ ω : aux_sym_3583 n ℂ →ₗ[ℂ] ℂ, w ≠ 0 ∧
      ad L ℂ a *ᵥ w = μ • w ∧ ω z = ν ∧ ∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w := fun μ ν v o p q => by
    obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_6643, aux_sym_9490⟩ := aux_lem_32432 (𝒜 := ad L ℂ '' Z) (by rintro _ ⟨x, r, rfl⟩ _ ⟨y, s, rfl⟩; exact aux_sym_3017 ((c x r).2 y s))
      ((ad L ℂ a).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ μ) ⊓ (ad L ℂ z).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ ν))
      ((Submodule.ne_bot_iff _).2 ⟨v, ⟨p, q⟩, o⟩) (by
        rintro _ ⟨x, r, rfl⟩ y ⟨s, s'⟩
        exact ⟨(aux_sym_7829 (aux_sym_3017 (c x r).1) y).trans ((congrArg _ s).trans (mulVec_smul ..)),
          (aux_sym_7829 (aux_sym_3017 ((c z m).2 x r)) y).trans ((congrArg _ s').trans (mulVec_smul ..))⟩)
    obtain ⟨i, aux_sym_4648⟩ := Function.ne_iff.1 aux_sym_6643
    have e : ∀ x (μ : ℂ), ad L ℂ x *ᵥ w = μ • w → ((w i)⁻¹ • LinearMap.proj i ∘ₗ (aux_sym_8534 L).flip w) x = μ := fun x μ r =>
      (congrArg ((w i)⁻¹ * · i) r).trans ((congrArg ((w i)⁻¹ * ·) (mul_comm μ (w i))).trans (inv_mul_cancel_left₀ aux_sym_4648 μ))
    exact ⟨w, _, aux_sym_6643, aux_sym_3055, e z ν aux_sym_2416, fun x r => (aux_sym_9490 _ ⟨x, r, rfl⟩).elim fun μ s => (e x μ s).symm ▸ s⟩
  have : ∀ μ : ℂ, ∃ ν' : ℂ, ∀ (ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ν = ν' := fun μ => by
    by_cases k : ∃ (ν : ℂ) (v : _), v ≠ 0 ∧ ad L ℂ a *ᵥ v = μ • v ∧ ad L ℂ z *ᵥ v = ν • v
    swap
    · exact ⟨0, fun ν v o p q => (k ⟨ν, v, o, p, q⟩).elim⟩
    obtain ⟨ν', v', o', p', q'⟩ := k
    refine ⟨ν', fun ν v o p q => ?_⟩
    obtain ⟨w, ω, aux_sym_6643, aux_sym_3055, rfl, aux_sym_2416⟩ := t μ ν v o p q
    obtain ⟨w', ω', h_step_31896, h_step_32168, rfl, h_step_39082⟩ := t μ ν' v' o' p' q'
    refine h w w' ω ω' aux_sym_6643 h_step_31896 aux_sym_2416 h_step_39082 fun x r => ?_
    obtain ⟨s, ⟨-, s1⟩, s2⟩ := aux_sym_216 aux_sym_5952 (I := ⊤) (fun _ _ _ => trivial) d le_top aux_sym_9440 aux_sym_4537 r.2 (c x r.1).1
    obtain ⟨ψ, f⟩ := aux_exists_lem_476 (show ad L ℂ s ∈ adjoin ℂ {ad L ℂ a} from s1)
    have e : ∀ w (ν : ℂ), w ≠ 0 → ad L ℂ a *ᵥ w = μ • w → ad L ℂ x *ᵥ w = ν • w → ν = ψ μ := fun w ν o p q => by
      have : ad L ℂ (x - s) *ᵥ w = (ν - ψ μ) • w := by rw [aux_sym_6328, sub_mulVec, q, f μ w p, sub_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 (this.symm.trans (aux_eq_zero_lem_275 s2 this))).resolve_right o)
    exact (e w _ aux_sym_6643 aux_sym_3055 (aux_sym_2416 x r.1)).trans (e w' _ h_step_31896 h_step_32168 (h_step_39082 x r.1)).symm
  choose ψ f using this
  obtain ⟨M, p, q⟩ := aux_lem_24774 (ad L ℂ a) ψ
  rwa [sub_eq_zero.1 (aux_sym_10206 (M := ad L ℂ z - M) d aux_sym_9322 (aux_sym_3017 (c z m).1).symm fun μ ν v r s => ?_)]
  obtain rfl | o := eq_or_ne v 0
  · exact mulVec_zero _
  · rw [sub_mulVec, s, q μ v r, f μ ν v o r s, sub_self]
end
theorem complex_le_of_submodule_lem {D : AuxStruct54} {y} {V 𝔰 : aux_sym_10453 D.n ℂ} {a c} (hu : AuxNs5891 y V) (aux_sym_6682 : Lie.Sub D.L V) (e : 𝔰 = aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y)) ⊓ (V ⊔ aux_sym_13 (aux_sym_5578 y)))
    (k : AuxNs2617 D.L 𝔰) (l : 𝔰 ≤ V) (m : D.aux_decl_364 y = aux_sym_5578 y ⊔ D.aux_sym_1508 (D.aux_decl_364 y)) (z : aux_sym_13 (aux_sym_5578 y) ≤ Submodule.span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)})
    (aux_sym_9440 : a ∈ V) (d : aux_sym_235 (ad D.L ℂ a)) (aux_sym_4537 : ∀ b ∈ V, (spectrum ℂ (ad D.L ℂ b)).ncard ≤ (spectrum ℂ (ad D.L ℂ a)).ncard) :
    ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, AuxNs4985 D.L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ aux_sym_13 (aux_sym_5578 y), ad D.L ℂ s ∈ adjoin ℂ {ad D.L ℂ a} := by
  have c : ∀ x ∈ aux_sym_13 (D.aux_decl_364 y), ∀ w ∈ aux_sym_13 (aux_sym_5578 y), ad D.L ℂ x *ᵥ w = 0 := fun x p w q => (aux_lem_4604 (S := ⊥)).2
    (fun _ r => (congrArg _ ((Submodule.mem_bot ℚ).1 r)).trans (map_zero _)) (aux_mem_lem_556 (V := D.aux_decl_364 y) (W := aux_sym_5578 y) (W' := ⊥) (fun x p w q => aux_iff_lem_1823.1 q.2 x p) x p w q)
  have aux_sym_10578 : aux_sym_13 (aux_sym_5578 y) ≤ aux_sym_13 (D.aux_decl_364 y) := aux_lem_4604.2 fun _ r => aux_lem_15541 r.1
  obtain ⟨w, aux_sym_3055, s, s1, rfl⟩ := Submodule.mem_sup.1 ((aux_lem_4604 (S := aux_sym_13 (aux_sym_5578 y) ⊔ aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y)))).2 (fun x p => by
    obtain ⟨w, aux_sym_3055, s, s1, rfl⟩ := Submodule.mem_sup.1 (m.le p)
    exact map_add (LT.aux_sym_5937 D.n) w s ▸ Submodule.add_mem_sup (aux_lem_15541 aux_sym_3055) (aux_lem_15541 s1)) (hu.1 aux_sym_9440))
  have s2 : s ∈ 𝔰 := e.ge ⟨s1, add_sub_cancel_left w s ▸ sub_mem (Submodule.mem_sup_left aux_sym_9440) (Submodule.mem_sup_right aux_sym_3055)⟩
  have r : ∀ x ∈ 𝔰, ad D.L ℂ (w + s) *ᵥ x = ad D.L ℂ s *ᵥ x := fun x p => by
    rw [aux_sym_5935, add_mulVec, aux_eq_zero_lem_1820 (c x (hu.1 (l p)) w aux_sym_3055), zero_add]
  refine ⟨𝔰 ⊓ LinearMap.ker (ad D.L ℂ (w + s)).mulVecLin, inf_le_left, fun x p q => ⟨p, (r x p).trans (aux_eq_zero_lem_1820 (q s ⟨s2,
    (r s s2).trans (aux_sym_6513 s)⟩))⟩, fun _ p => sup_le (c := (adjoin ℂ {ad D.L ℂ (w + s)}).toSubmodule.comap (aux_sym_5248 D.L ℂ)) (fun b p =>
      aux_decl_511 D.mem d aux_sym_9440 aux_sym_4537 (W.aux_lem_19419 k) l aux_sym_6682 (fun x q => (r x q).symm ▸ k.1 s s2 x q) p.1 p.2) (z.trans (Submodule.span_le.2 fun b p =>
        aux_sym_364 D.mem d aux_sym_9440 aux_sym_4537 (fun x q => ⟨c _ (hu.1 aux_sym_9440) x q, c x (aux_sym_10578 q)⟩) p.1 (aux_lem_7463 (aux_lem_23367 p.2)) fun v v' ω ω' o o' f f' g => ?_)) p⟩
  have := hu.2 2 ![1, -1] ![v, v'] ![ω, ω'] (Fin.forall_fin_two.2 ⟨⟨o, f⟩, o', f'⟩) (fun x q => by
    obtain ⟨u, u1, t, t1, rfl⟩ := Submodule.mem_sup.1 q.2
    simp [-map_add, g _ ⟨q.1, add_mem u1 (l (e.ge ⟨t1, add_sub_cancel_left u t ▸ sub_mem (Submodule.mem_sup_right q.1)
      (Submodule.mem_sup_left u1)⟩))⟩]) b p.1
  simpa [add_neg_eq_zero] using this

end aux_sym_6671.aux_sym_3199.aux_sym_1065
