import Proofs.Metric.ZmodPrimeDist9
import Proofs.Topology.FilterContinuousDistMem
import Proofs.ZMod.ZmodPrimeNnreal3
import Proofs.Finset.SubgroupNnrealFinset

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

private theorem aux_lem_8103 {α β : Type} [Fintype α] [Fintype β] {V : aux_sym_1797 → α} (h : AuxNs2909 V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : AuxNs2909 fun ω => f (V ω) :=
  aux_sym_4366.aux_lem_29502 h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem aux_eq_lem_4031 {Γ Δ : Type} {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [aux_sym_7494 y' (x ⊞₂ y), (dist_eq_lem_62 h hN hx hy hy').2]

theorem aux_lem_17963 : primeNnrealDef_3 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', h_step_42058, ind⟩ := aux_lem_9289 (ZMod (p ^ (j + 1))) hE.1
  have u : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨hE, h_step_42058, ind.symm⟩
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_19 (p := p) j
  have four : AuxNs2909 fun ω => ((aux_sym_1611 p 0 (E ω), aux_sym_1611 p 0 (E' ω)), (aux_sym_5456 p j (E ω), aux_sym_5456 p j (E' ω))) :=
    (aux_sym_4366.aux_lem_29502 u ((zmod_bijective_lem_7 j).prodMap (zmod_bijective_lem_7 j))).comp
      (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _))
  let N : aux_sym_1797 → ZMod p := aux_sym_1611 p 0 ∘ E
  let N' : aux_sym_1797 → ZMod p := aux_sym_1611 p 0 ∘ E'
  let L : aux_sym_1797 → ZMod (p ^ j) := aux_sym_5456 p j ∘ E
  let L' : aux_sym_1797 → ZMod (p ^ j) := aux_sym_5456 p j ∘ E'
  let S : aux_sym_1797 → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : AuxNs2909 (aux_sym_352 N (aux_sym_352 N' (aux_sym_352 L' S))) := aux_lem_8103 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : AuxNs2909 (aux_sym_352 N' (aux_sym_352 N (aux_sym_352 S L'))) := aux_lem_8103 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : AuxNs2909 (aux_sym_352 N (aux_sym_352 N' (aux_sym_352 L L'))) := aux_lem_8103 four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h_step_46250, hA₁, iA⟩ := aux_sym_3104.1 hA
  obtain ⟨h_step_35301, hA₂, h_step_46060⟩ := aux_sym_3104.1 hA₁
  obtain ⟨h_step_3717, uS, -⟩ := aux_sym_3104.1 hA₂
  obtain ⟨-, hB₁, aux_sym_6562⟩ := aux_sym_3104.1 hB
  obtain ⟨-, -, iB'⟩ := aux_sym_3104.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := aux_sym_3104.1 hC
  obtain ⟨-, h_step_33342, h_step_38380⟩ := aux_sym_3104.1 hC₁
  obtain ⟨h_step_16946, -, h_step_48094⟩ := aux_sym_3104.1 (aux_sym_4366.aux_lem_3356 u)
  have h_step_28103 : auxDef_10189 (aux_sym_352 N' fun ω => E ω + E' ω) (aux_sym_352 N' (aux_sym_352 N S)) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (zmod_bijective_lem_7 j).1 ?_⟩
    simp only [Prod.mk.injEq, aux_sym_1907, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_step_55197 : auxDef_10189 (aux_sym_352 N' (aux_sym_352 N S)) (aux_sym_352 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (aux_sym_1611 p 0) e.2
    have h := congrArg (aux_sym_5456 p j) e.2
    rw [aux_sym_1907, aux_sym_1907, e.1] at d
    have aux_sym_2971 := add_right_cancel d
    rw [hκ, hκ, e.1, aux_sym_2971] at h
    exact ⟨e.1, aux_sym_2971, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (aux_decl_574 g E)
    rw [smul_comm, hq.eqv g E hE]
  have h_step_372 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (aux_sym_3104 (E := aux_sym_1611 p 0 ∘ E) (E' := aux_sym_5456 p j ∘ E)).1
      (aux_sym_4366.aux_lem_29502 hE (zmod_bijective_lem_7 j))
    show g • ρ • pre R q E = ρ • pre R q (aux_decl_574 g E)
    rw [smul_comm, pre, pre, aux_sym_5795, smul_comm g R, aux_sym_7913 g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := aux_sym_9505 W N'
  set Q := ρ • q L'
  set F' := l • aux_sym_9505 W fun ω => E ω + E' ω with hF'
  have aux_sym_2268 : AuxNs3846 a := aux_lem_13361 h_step_35301.1
  have fa : aux_sym_34 N' a := aux_sym_9660 h_step_35301.1
  have nb : AuxNs3846 (l • aux_sym_9505 W N) := (aux_lem_13361 h_step_46250.1).smul l
  have fb : aux_sym_34 N (l • aux_sym_9505 W N) := (aux_lem_5172 N).1.smul l _ (aux_sym_9660 h_step_46250.1)
  have aux_sym_3081 : aux_sym_34 S (l • aux_sym_9505 W S) := (aux_lem_5172 S).1.smul l _ (aux_sym_9660 uS.1)
  have aux_sym_3294 : aux_sym_34 L' Q := (aux_lem_5172 L').1.smul ρ _ (hq.eqv.aux_sym_35 h_step_3717)
  have h_step_46425 : AuxNs3846 F' := (aux_lem_13361 h_step_16946.1).smul l
  have aux_sym_5389 : aux_sym_34 (fun ω => E ω + E' ω) F' := (aux_lem_5172 _).1.smul l _ (aux_sym_9660 h_step_16946.1)
  have h_step_43641 : auxDef_10189 N' E' := fun _ _ e => congrArg (aux_sym_1611 p 0) e
  have h_step_13046 : auxDef_10189 L' E' := fun _ _ e => congrArg (aux_sym_5456 p j) e
  have h_step_30956 : ∀ c : ℝ≥0, aux_sym_34 N' (c • a) := fun c => (aux_lem_5172 N').1.smul c _ fa
  have aux_sym_4598 : aux_sym_34 E' (Q ⊞₂ s • a) := (aux_lem_5172 E').1.box _ (aux_sym_3294.mono h_step_13046) _ ((h_step_30956 s).mono h_step_43641)
  have key : ρ • pre R q E' ⊞₂ F' = l • aux_sym_9505 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • aux_sym_9505 W S)) := by
    have h_step_28723 : Indep N' (aux_sym_352 N S) := aux_sym_6562.mono (AuxNs6234.aux_lem_22342 _) fun _ _ e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • aux_sym_9505 W N ⊞₂ l • aux_sym_9505 W S) := by
      rw [hF', ← aux_sym_7451, ← aux_sym_7451, ← aux_sym_7451, ← (aux_sym_9780 (h_step_48094.symm.mono h_step_43641 (AuxNs6234.aux_lem_22342 _))).1,
        aux_eq_lem_12077 h_step_28103 h_step_55197, (aux_sym_9780 h_step_28723).1, (aux_sym_9780 (iB'.mono (AuxNs6234.aux_lem_22342 _) (AuxNs6234.aux_sym_10186 _ _))).1]
    have o₁ : auxDef_10189 S (aux_sym_352 N' (aux_sym_352 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : auxDef_10189 N' (aux_sym_352 N' (aux_sym_352 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have aux_sym_2174 : auxDef_10189 L' (aux_sym_352 N' (aux_sym_352 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_step_24482 : aux_sym_34 (aux_sym_352 N' (aux_sym_352 L' S)) (l • aux_sym_9505 W S ⊞₂ l • a) := (aux_lem_5172 _).1.box _ (aux_sym_3081.mono o₁) _ ((h_step_30956 l).mono o₂)
    have h_step_12749 : aux_sym_34 (aux_sym_352 N' (aux_sym_352 L' S)) (Q ⊞₂ s • a) := (aux_lem_5172 _).1.box _ (aux_sym_3294.mono aux_sym_2174) _ ((h_step_30956 s).mono o₂)
    have prod := (dist_eq_lem_155 h_step_46060 (aux_sym_2268.smul l) (aux_sym_2268.smul s) (by rw [aux_sym_2792]; exact aux_sym_2268.smul _) (h_step_30956 l) (h_step_30956 s)
      (aux_sym_3081.mono (AuxNs6234.aux_sym_2975 _ _)) (aux_sym_3294.mono (AuxNs6234.aux_sym_10186 _ _))).2.2
    rw [pre, aux_sym_7451, smul_smul, aux_sym_7494 _ Q, ← hs, ← AuxNs3948.eq_of_nnreal_lem_413,
      aux_sym_7494 (Q ⊞₂ s • a ⊞₂ l • a) F', aux_sym_7494 (Q ⊞₂ s • a) (l • a),
      ← aux_eq_lem_4031 h_step_48094 h_step_46425 aux_sym_5389 ((h_step_30956 l).mono h_step_43641) aux_sym_4598, aux_sym_7494 F' (l • a), split,
      aux_eq_lem_4031 iA nb fb (aux_sym_3081.mono o₁) ((h_step_30956 l).mono o₂), aux_eq_lem_4031 iA nb fb h_step_24482 h_step_12749, aux_sym_7494 (l • aux_sym_9505 W S) (l • a),
      aux_sym_7494 Q (s • a), prod, aux_sym_2792, add_comm l s, aux_sym_7494 (l • aux_sym_9505 W S) Q]

  have fU : aux_sym_34 (aux_sym_352 L L') (Q ⊞₂ l • aux_sym_9505 W S) := (aux_lem_5172 _).1.box _ (aux_sym_3294.mono (AuxNs6234.aux_sym_2975 _ _)) _
    (aux_sym_3081.mono fun _ _ e => by simp only [aux_sym_352, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_step_45559 : auxDef_10189 E (aux_sym_352 N L) := fun _ _ e => (zmod_bijective_lem_7 j).1 e
  have h_step_42050 : auxDef_10189 (aux_sym_352 N L) E := fun _ _ e => by simp only [aux_sym_352, N, L, Function.comp, e]
  calc aux_decl_243 W l (fun E => ρ • pre R q E) E = aux_decl_921 E (ρ • pre R q E' ⊞₂ F') := eq_of_nnreal_lem_159 h_step_372 l u
    _ = aux_decl_921 (aux_sym_352 N L) (l • aux_sym_9505 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • aux_sym_9505 W S))) := by rw [key, aux_eq_lem_9214 h_step_45559 h_step_42050]
    _ = l • aux_sym_9505 W N ⊞₂ aux_decl_921 L (Q ⊞₂ l • aux_sym_9505 W S) :=
      aux_eq_lem_3106 iC h_step_38380 (AuxNs6234.aux_sym_10186 _ _) nb fb (aux_sym_2268.smul _) (h_step_30956 _) fU
    _ = pre l (aux_decl_243 W l fun E => ρ • q E) E := by rw [pre, eq_of_nnreal_lem_159 eqv l h_step_33342]

end aux_sym_5167.E.AuxNs6906
