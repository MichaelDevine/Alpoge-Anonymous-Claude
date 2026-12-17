import Proofs.Metric.ZmodPrimeDist21

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

private theorem aux_lem_21416 {x : aux_sym_6687 W j} (hx : AuxStruct273 x) : AuxStruct273 (x.up (j + 1)) :=
  ⟨hx.eqv.comp (zmod_lem_146 (Nat.le_succ j)), fun _ hE =>
      hx.aux_sym_3123 _ (hE.comp (zmod_lem_146 (Nat.le_succ j)))⟩

private theorem aux_eq_lem_16423 (x : aux_sym_6687 W j) : auxDef_6216 x = pre 1 x := funext fun L => by simp [auxDef_6216, pre]

private theorem aux_eq_lem_9520 (x : aux_sym_6687 W j) : (auxDef_6216 x).up (j + 1 + 1) = auxDef_6216 (x.up (j + 1)) :=
  funext fun L => by
  have low : aux_sym_1611 p 0 ∘ aux_sym_27 p (j + 1) ∘ L = aux_sym_1611 p 0 ∘ L :=
      funext fun ω => eq_of_zmod_lem_174 (by omega) (by omega) _
  have high : aux_sym_5456 p j ∘ aux_sym_27 p (j + 1) ∘ L = aux_sym_27 p j ∘ aux_sym_5456 p (j + 1) ∘ L :=
    funext fun ω => (aux_sym_4366.eq_of_zmod_lem_232 (Nat.le_succ j) _).symm
  simp only [aux_sym_6687.up, auxDef_6216, low, high]

theorem aux_lem_22378 (h_step_32103 : primeNnrealDef_7) (h_step_7580 : primeNnrealDef_6) :
    primeNnrealDef_4 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨aux_sym_8270, h_step_49106, aux_sym_8639⟩, ⟨lx, h_step_3128, lq⟩, split⟩ := h
  have one : ∀ {k} {y : aux_sym_6687 W k}, Le y (aux_sym_9505 W) → Le y fun E => (1 : ℝ≥0) • aux_sym_9505 W E := fun hy => by
    simpa using hy
  have h_step_8300 := h_step_7580 aux_sym_8270 (one lx)
  have h_step_39285 := h_step_7580 h_step_49106 (one h_step_3128)
  have aux_sym_8446 := h_step_7580 aux_sym_8639 lq
  have nu := aux_lem_21416 h_step_49106
  refine ⟨⟨aux_eq_lem_16423 x ▸ h_step_8300.1, aux_eq_lem_16423 x' ▸ h_step_39285.1, aux_sym_8446.1⟩, ⟨?_, ?_, aux_sym_8446.2.1⟩, ?_⟩
  · rw [aux_eq_lem_16423]
    simpa using h_step_8300.2.1
  · rw [aux_eq_lem_16423]
    simpa using h_step_39285.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂))
      (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂))) :=
    (aux_sym_4366.aux_lem_29502 hA ((zmod_bijective_lem_7 (j + 1)).prodMap
        (zmod_bijective_lem_7 (j + 1)))).comp
      (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := aux_sym_3104.1 all
  have h_step_42958 : Indep (aux_sym_352 (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂))
      (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂))) Z :=
    hi.mono (aux_sym_4366.aux_lem_24822 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((aux_sym_1611 p 0 a.1, aux_sym_1611 p 0 a.2), (aux_sym_5456 p (j + 1) a.1, aux_sym_5456 p (j + 1) a.2)))
          (aux_sym_352 A₁ A₂)) fun _ _ e => e
  have h_step_25364 := aux_lem_14674 hNB h_step_42958
  have h_step_10233 := AuxNs1721.aux_lem_28188 h_step_42958 (AuxNs1721.aux_sym_2975 _ _)
  have h_step_38930 : auxDef_10189 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_step_56145 : auxDef_10189 (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_step_37038 : ∀ (y : aux_sym_6687 W (j + 1)), AuxStruct273 y → ∀ s : ℤ,
      aux_sym_34 (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z)
              (y (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hB s)).1).mono (aux_lem_12929 h_step_38930 h_step_56145 s)
  have h_step_37766 := (nu.eqv.aux_sym_35 (aux_sym_3104.1 hB).2.1).mono h_step_56145
  have aux_sym_10901 : ∀ v, aux_sym_34 (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (AuxNs1721.aux_sym_2975 _ _)
  have h_step_1615 : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z)
      ((l • x (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1)
          (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => aux_sym_459 (aux_sym_459 (of_nnreal_lem_478 (h_step_37038 x aux_sym_8270 _) l) (of_nnreal_lem_478 h_step_37766 l)) (aux_sym_10901 v)
  have label : ∀ v : Fin 3, (l • auxDef_6216 x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (auxDef_6216 x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂
        ((l • x (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1)
            (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [aux_eq_lem_9520, aux_eq_lem_16423, aux_eq_lem_16423, ← aux_sym_7451, h_step_32103 aux_sym_8270 (one lx) nu A₁ A₂ hA,
        one_smul, aux_sym_7451, aux_sym_7451]
    exact (dist_eq_lem_62 h_step_25364 ((aux_lem_13361 hN.1).smul l) (of_nnreal_lem_478 (aux_sym_9660 hN.1) l)
      (aux_sym_459 (of_nnreal_lem_478 (h_step_37038 x aux_sym_8270 _) l) (of_nnreal_lem_478 h_step_37766 l)) (aux_sym_10901 v)).2.symm
  have h_step_49228 : (nnrealDef_28 θ fun v => (l • auxDef_6216 x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (auxDef_6216 x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂ nnrealDef_28 θ fun v =>
        (l • x (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1)
            (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have aux_sym_5108 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [nnrealDef_28, nnreal_eq_of_zmod_lem_4 (zmod_injective_lem hp) hN h_step_25364 h_step_1615 l 6, Nat.cast_ofNat,
      eq_of_nnreal_lem_38 hN h_step_25364 (of_zmod_lem_33 (zmod_injective_lem hp) h_step_1615 6) weight, aux_sym_5108]
  have h_step_52151 : (pre R q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • (auxDef_6216 x').up (j + 1 + 1) A₂) ⊞₂ nnrealDef_28 θ c =
      R • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂
        ((q (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ nnrealDef_28 θ c) := by
    have aux_sym_9348 : R • auxDef_6216 (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [auxDef_6216, pre, aux_sym_7451]
    rw [aux_eq_lem_9520, aux_sym_9348, h_step_32103 aux_sym_8639 lq (AuxNs2796.of_nnreal_lem_113 nu R) A₁ A₂ hA 6]
    exact (dist_eq_lem_62 h_step_25364 ((aux_lem_13361 hN.1).smul R) (of_nnreal_lem_478 (aux_sym_9660 hN.1) R)
      (aux_sym_459 (h_step_37038 q aux_sym_8639 6) (of_nnreal_lem_478 h_step_37766 R)) (of_nnreal_lem_312 hp h_step_25364.2.1 aux_sym_10901 θ)).2.symm
  rw [h_step_49228, h_step_52151]
  exact (pow_le_pow_left₀ dist_nonneg (AuxNs5947.dist_lem_17 _ _ _) 2).trans
      (split _ _ Z c hB h_step_10233 hc)

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

private theorem aux_lem_8103 {α β : Type} [Fintype α] [Fintype β] {V : aux_sym_1797 → α} (h : AuxNs2909 V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : AuxNs2909 fun ω => f (V ω) :=
  aux_sym_4366.aux_lem_29502 h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem aux_eq_lem_4031 {Γ Δ : Type} {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
    {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y)
    (hy' : aux_sym_34 Z' y') :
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
  have hA : AuxNs2909 (aux_sym_352 N (aux_sym_352 N' (aux_sym_352 L' S))) :=
      aux_lem_8103 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : AuxNs2909 (aux_sym_352 N' (aux_sym_352 N (aux_sym_352 S L'))) :=
      aux_lem_8103 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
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
      rw [hF', ← aux_sym_7451, ← aux_sym_7451, ← aux_sym_7451,
          ← (aux_sym_9780 (h_step_48094.symm.mono h_step_43641 (AuxNs6234.aux_lem_22342 _))).1,
        aux_eq_lem_12077 h_step_28103 h_step_55197, (aux_sym_9780 h_step_28723).1,
            (aux_sym_9780 (iB'.mono (AuxNs6234.aux_lem_22342 _) (AuxNs6234.aux_sym_10186 _ _))).1]
    have o₁ : auxDef_10189 S (aux_sym_352 N' (aux_sym_352 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : auxDef_10189 N' (aux_sym_352 N' (aux_sym_352 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have aux_sym_2174 : auxDef_10189 L' (aux_sym_352 N' (aux_sym_352 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_step_24482 : aux_sym_34 (aux_sym_352 N' (aux_sym_352 L' S)) (l • aux_sym_9505 W S ⊞₂ l • a) :=
        (aux_lem_5172 _).1.box _ (aux_sym_3081.mono o₁) _ ((h_step_30956 l).mono o₂)
    have h_step_12749 : aux_sym_34 (aux_sym_352 N' (aux_sym_352 L' S)) (Q ⊞₂ s • a) :=
        (aux_lem_5172 _).1.box _ (aux_sym_3294.mono aux_sym_2174) _ ((h_step_30956 s).mono o₂)
    have prod := (dist_eq_lem_155 h_step_46060 (aux_sym_2268.smul l) (aux_sym_2268.smul s) (by rw [aux_sym_2792]; exact aux_sym_2268.smul _)
        (h_step_30956 l) (h_step_30956 s)
      (aux_sym_3081.mono (AuxNs6234.aux_sym_2975 _ _)) (aux_sym_3294.mono (AuxNs6234.aux_sym_10186 _ _))).2.2
    rw [pre, aux_sym_7451, smul_smul, aux_sym_7494 _ Q, ← hs, ← AuxNs3948.eq_of_nnreal_lem_413,
      aux_sym_7494 (Q ⊞₂ s • a ⊞₂ l • a) F', aux_sym_7494 (Q ⊞₂ s • a) (l • a),
      ← aux_eq_lem_4031 h_step_48094 h_step_46425 aux_sym_5389 ((h_step_30956 l).mono h_step_43641) aux_sym_4598, aux_sym_7494 F' (l • a), split,
      aux_eq_lem_4031 iA nb fb (aux_sym_3081.mono o₁) ((h_step_30956 l).mono o₂), aux_eq_lem_4031 iA nb fb h_step_24482 h_step_12749,
          aux_sym_7494 (l • aux_sym_9505 W S) (l • a),
      aux_sym_7494 Q (s • a), prod, aux_sym_2792, add_comm l s, aux_sym_7494 (l • aux_sym_9505 W S) Q]

  have fU : aux_sym_34 (aux_sym_352 L L') (Q ⊞₂ l • aux_sym_9505 W S) :=
      (aux_lem_5172 _).1.box _ (aux_sym_3294.mono (AuxNs6234.aux_sym_2975 _ _)) _
    (aux_sym_3081.mono fun _ _ e => by simp only [aux_sym_352, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_step_45559 : auxDef_10189 E (aux_sym_352 N L) := fun _ _ e => (zmod_bijective_lem_7 j).1 e
  have h_step_42050 : auxDef_10189 (aux_sym_352 N L) E := fun _ _ e => by simp only [aux_sym_352, N, L, Function.comp, e]
  calc aux_decl_243 W l (fun E => ρ • pre R q E) E = aux_decl_921 E (ρ • pre R q E' ⊞₂ F') := eq_of_nnreal_lem_159 h_step_372 l u
    _ = aux_decl_921 (aux_sym_352 N L) (l • aux_sym_9505 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • aux_sym_9505 W S))) := by
      rw [key, aux_eq_lem_9214 h_step_45559 h_step_42050]
    _ = l • aux_sym_9505 W N ⊞₂ aux_decl_921 L (Q ⊞₂ l • aux_sym_9505 W S) :=
      aux_eq_lem_3106 iC h_step_38380 (AuxNs6234.aux_sym_10186 _ _) nb fb (aux_sym_2268.smul _) (h_step_30956 _) fU
    _ = pre l (aux_decl_243 W l fun E => ρ • q E) E := by rw [pre, eq_of_nnreal_lem_159 eqv l h_step_33342]

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

private theorem of_zmod_lem_65 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs2909 (aux_sym_1611 p 0 ∘ L) ∧ AuxNs2909 (aux_sym_5456 p j ∘ L) ∧ Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_5456 p j ∘ L) :=
  aux_sym_3104.1 (aux_sym_4366.aux_lem_29502 hL (zmod_bijective_lem_7 j))

private theorem eq_of_zmod_lem_226 {j : ℕ} {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    aux_sym_9505 W L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_5456 p j ∘ L) := by
  rw [← (aux_sym_9780 (of_zmod_lem_65 hL).2.2).1]
  exact aux_eq_lem_12077 (fun _ _ e => (zmod_bijective_lem_7 j).1 e) fun _ _ e => by
    simp only [aux_sym_352, Function.comp, e]

private theorem zmod_eq_lem_228 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) :
    ∀ j (E : aux_sym_1797 → ZMod (p ^ j)), AuxNs2909 E → aux_decl_293 L j j E = aux_sym_9505 W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show aux_decl_293 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((aux_eq_lem_12077 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (aux_eq_zero_lem_579 ())).symm
  | j + 1, E, hE => by
    rw [eq_of_zmod_lem_226 hE, ← zmod_eq_lem_228 L j _ (of_zmod_lem_65 hE).2.1]
    rfl

theorem aux_lem_942 : zmodPrimeNnrealDef_7 := by
  intro p _ _ W _ j l η D L E hE
  exact zmod_eq_lem_228 L j E hE

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs4209
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [Fintype Γ]

theorem aux_lem_29612 {x y : (aux_sym_1797 → Γ) → W.M.F} (h : ∀ E, AuxNs2909 E → x E = y E) (hy : AuxStruct273 y) : AuxStruct273 x where
  eqv g E hE := by rw [h E hE, h _ (hE.aux_decl_574 g), hy.eqv g E hE]
  aux_sym_3123 E hE := h E hE ▸ hy.aux_sym_3123 E hE

theorem aux_lem_33379 [AddCommGroup Γ] {x y z : (aux_sym_1797 → Γ) → W.M.F} (h : ∀ E, AuxNs2909 E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show AuxNs2909 fun ω => E ω + E' ω from (hE.aux_lem_5600 id).aux_decl_90), h E hE.aux_decl_90,
                      hy E E' hE]

theorem of_nnreal_lem_113 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (c : ℝ≥0) : AuxStruct273 fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  aux_sym_3123 E hE := (hx.aux_sym_3123 E hE).smul c

theorem aux_eq_lem_5089 {j : ℕ} (x : aux_sym_6687 W j) : pre 1 x = auxDef_6216 x :=
  funext fun L => by simp only [pre, auxDef_6216, one_smul]

theorem aux_lem_5590 {j : ℕ} (c : ℝ≥0) (x : aux_sym_6687 W j) : pre c (fun E => c • x E) = fun E => c • auxDef_6216 x E :=
  funext fun L => by simp only [pre, auxDef_6216, aux_sym_10020.aux_sym_7451]

theorem aux_eq_lem_15179 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) (i j : ℕ) :
    aux_decl_293 L (i + 1) (j + 1) = auxDef_6216 (aux_decl_293 L i j) := by
  simp only [aux_decl_293]

theorem aux_lem_1715 [NeZero p] [W.IsDense] (h_step_7580 : primeNnrealDef_6) {D : AuxNs413 W} {η l : ℝ}
    (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l)
    (L : AuxNs896 D η l) : ∀ i j, AuxStruct273 (aux_decl_293 L i j) ∧ Le (aux_decl_293 L i j) (aux_sym_9505 W)
  | 0, j => ⟨(L.good j).aux_sym_2841, (L.good j).aux_sym_10656 aux_sym_5649⟩
  | i + 1, 0 => ⟨(L.good 0).aux_sym_2841, (L.good 0).aux_sym_10656 aux_sym_5649⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := aux_lem_1715 h_step_7580 aux_sym_5649 L i j
    have h := h_step_7580 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [aux_eq_lem_5089, one_smul] at h
    rw [aux_eq_lem_15179]
    exact ⟨h.1, h.2.1⟩

end AuxNs4209

open AuxNs4209 in
theorem aux_lem_15380 (h_step_29799 : AuxNs1983) (h_step_7580 : primeNnrealDef_6)
    (h_step_29817 : primeNnrealDef_4) (h_step_15442 : primeNnrealDef_3) : AuxNs4209 := by
  intro p _ _ W _ n i j l ρ t J η D L hN aux_sym_5649 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_step_29799 L hN aux_sym_5649 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (aux_sym_11024 η l) q, h_step_29817 hN.aux_sym_650 hN.sum hq, ?_⟩
    have eq := h_step_15442 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.aux_sym_2841.2.2
    have hu := aux_lem_1715 h_step_7580 aux_sym_5649 L i (j + 1)
    have h := h_step_7580 hm (aux_lem_2224 (hq.aux_sym_2841.2.2.eqv.smul ρ) l)
    refine ⟨aux_lem_29612 eq h.1, aux_lem_33379 eq ?_⟩
    have := h.2.2 _ (of_nnreal_lem_113 hu.1 l) hle
    rwa [aux_lem_5590] at this

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs2732

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Q : ℕ} {Δ : Type}

theorem eq_of_zmod_nnreal_lem_83 {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (aux_sym_5944 : Loc Z) (ha : aux_sym_34 Z a)
    {V : aux_sym_1797 → ℤ} (hV : Loc V) {g : auxDef_4947} (hg : aux_decl_574 g Z = Z) :
    g • nnrealDef_212 Z x a l V = nnrealDef_212 Z x a l (aux_decl_574 g V) := by
  have loc : Loc (aux_sym_76 (x ∘ Z) V) := (aux_sym_5944.aux_sym_352 hV).aux_decl_1006 fun ω ω' h => by
    simp only [aux_sym_352, aux_sym_76, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [nnrealDef_212, nnrealDef_212, aux_eq_lem_10587, aux_sym_5795, ha g hg, smul_comm, aux_sym_7913 g loc]
  have move : aux_decl_574 g (aux_sym_76 (x ∘ Z) V) = aux_sym_76 (x ∘ aux_decl_574 g Z) (aux_decl_574 g V) := rfl
  rw [move, hg]

end AuxNs2732

open AuxNs2732 in
theorem aux_lem_9184 : AuxNs2732 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := aux_lem_9289 (ZMod (p ^ j)) hs.loc
  have h_step_10094 : aux_sym_34 E₀ (nnrealDef_212 Z x a l (aux_sym_1850 E₀)) :=
    (aux_lem_12094 (aux_sym_1850 E₀) _).mono fun ω ω' h => by simp only [aux_sym_1850, h]
  obtain ⟨eqv, -⟩ := aux_eq_lem_10563 h₀ h_step_10094
  refine ⟨auxDef_13770 E₀ (nnrealDef_212 Z x a l (aux_sym_1850 E₀)), eqv, fun E hE h_step_38355 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.aux_sym_352 i₀.2.1) (h_step_38355.1.aux_sym_352 h_step_38355.2.1)
    (aux_sym_1069.aux_lem_3397 i₀ h_step_38355 (aux_sym_1069.aux_lem_22646 h₀ hE) fun _ => rfl)
  have aux_sym_3303 : aux_decl_574 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have aux_sym_2350 : aux_decl_574 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← aux_sym_3303, aux_eq_lem_8032 h_step_10094, eq_of_zmod_nnreal_lem_83 l hs.loc hs.fix
      (i₀.1.aux_decl_1006 fun ω ω' h => by simp only [aux_sym_1850, h]) aux_sym_2350]
  rfl

end aux_sym_5167.E.AuxNs6906

end

end
