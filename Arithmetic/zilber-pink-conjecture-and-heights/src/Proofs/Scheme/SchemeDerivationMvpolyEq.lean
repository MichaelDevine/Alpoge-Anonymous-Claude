import Proofs.Scheme.SchemeMvpolyMatrix3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem eq_of_complex_lem_191 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem aux_lem_28682 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem aux_lem_30461 {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : aux_sym_5591 (θ a) (F.aux_sym_138 θ c a) :=
  ⟨_, inv_ne_zero h0, aux_lem_31831 θ c a⟩
theorem aux_sym_7729.aux_sym_208 {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : aux_sym_7729 K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem mem_of_matrix_det_lem_6 {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem complex_of_subfield_lem_4 {M n ω : ℕ} {𝒥 : AuxNs536 g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    aux_sym_7729 K fun x : aux_sym_6058 𝒥 n ω → ℂ => aux_sym_378 x ε i j := (aux_sym_7729.aux_sym_353 _).add (aux_sym_7729.aux_sym_39 _ fun _ => (aux_sym_7729.aux_sym_353 _).mul (aux_sym_7729.aux_sym_353 _))
theorem aux_lem_22885 {G : ℕ} {α : AuxNs196 G ℚ} {𝔩 h_step_24355 𝔨 h_step_22272 : Lie G} (h : aux_sym_8668 α 𝔩 h_step_24355) (h' : aux_sym_8668 α 𝔨 h_step_22272) : aux_sym_8668 α (𝔩 ⊓ 𝔨) (h_step_24355 ⊓ h_step_22272) :=
  fun A => and_congr (h A) (h' A)

theorem aux_sym_2287 (k : aux_sym_6675) {M n ω : ℕ} {𝒥 : AuxNs536 g r M} {x : aux_sym_6058 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (aux_sym_10287 : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, aux_sym_10287 j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, aux_sym_10287 j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => aux_sym_10287 j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ subfieldComplexDef_10 C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (aux_sym_3063 g r M)) ℂ), Over F.aux_sym_4014 Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * aux_sym_10287 j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose aux_sym_10287 d1 d2 using fun j => k.fld_2307.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, aux_sym_10146, aux_sym_10046⟩ := k.fld_2307.2 n aux_sym_10287
  have d3 : ∀ j i, aux_sym_10287 j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => aux_sym_10287 j (x (inl (inl (inr (inl i)))))) :=
    aux_lem_558.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨aux_sym_10287, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    aux_sym_10046 _ _ li, fun y Q o h j => ?_⟩
  have := aux_sym_10146 _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (le_of_complex_lem_46 C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem aux_lem_4642 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (h_step_18377 : auxDef_2462) (aux_sym_10150 : subfieldComplexEventuallyDef) (aux_sym_7426 : complexDef_459) : auxDef_2668 := by
  intro g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (b.fld_134 g) (AuxNs1460.aux_decl_400 (b.fld_2453 g) (AuxNs1460.aux_decl_400 (b.fld_295 g) (h_step_18377 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, h_step_25426, h_step_31044, aux_sym_5116⟩ := as r
  obtain ⟨S, S1, aux_sym_7370, aux_sym_9301⟩ := finrank_complex_eq_zero_lem 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  have aux_sym_10135 := b.aux_sym_10487 g r M c 𝒯 hg
  obtain ⟨⟨h_step_53088, hm⟩, hd⟩ := b.aux_sym_4840 g r M c 𝒯 hg
  have pl := fun p : ℕ → aux_sym_3628 (g + r) => aux_sym_10150 g r M c 𝒯 hg F.aux_sym_4014 𝒰 p inferInstance le_rfl
  have h_step_43764 : ∀ 𝔲 (D : AuxNs462 g r M 𝔲), ∀ T ∈ aux_sym_10858 g r, D.aux_sym_7125 T = aux_sym_332 F.aux_sym_4014 (D.θ T) := fun 𝔲 D T hT =>
    (((aux_sym_10135 𝔲 D).2.1 F.aux_sym_4014).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ aux_sym_5353 g r M, ∀ T ∈ aux_sym_10858 g r, aux_sym_5591 (co M T) (co M (aux_sym_47 γ.1 T)) := fun γ h => ((aux_sym_9404.mem γ).1 h).2
  obtain ⟨𝒥, h_step_6528, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (aux_sym_5355 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) h_step_25426).1 (Eventually.of_forall fun m => by
    have := aux_sym_7426 hg hs hu aux_sym_5116 S1 aux_sym_9301 (hp m).1
    rwa [(hp m).2, (hp 0).1.aux_eq_lem_13396 l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, aux_sym_7356⟩ := eventually_filter_exists_lem_3 (α := aux_sym_3628 (g + r) × (aux_sym_6058 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ aux_sym_10858 g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT aux_sym_7356
  clear ev
  have h_step_35739 := 𝒥.aux_sym_4293.2
  have aux_sym_1878 : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.aux_sym_138 (co M) 𝒥.c₀ (T m) :=
    aux_sym_7356.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.aux_decl_367 F.aux_sym_4014 (T m) = D.aux_decl_367 F.aux_sym_4014 (p m) ∧
      aux_sym_332 F.aux_sym_4014 (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (aux_sym_7356.and aux_sym_1878).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, aux_sym_6317, -⟩ := aux_sym_2287 k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at aux_sym_6317
    have r1 := aux_sym_6317.trans (le_of_subfield_complex_lem_7 k.hRK C n0)
    have r2 := ((k.hRK _ _ F.aux_sym_4014 _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (le_of_complex_lem_46 C)).1
    have aux_sym_1252 := (((aux_sym_10135 𝔲 D).2.1 F.aux_sym_4014).2.2 _ (hT m)).2.1
    have sub : D.aux_decl_367 F.aux_sym_4014 (T m) ⊆ D.aux_decl_367 F.aux_sym_4014 (p m) := aux_lem_18486 (aux_lem_14958 _ _ _ _) h.loc
    have aux_sym_8663 : D.aux_sym_7125 (T m) ≤ D.aux_sym_7125 (p m) := D.aux_lem_17863 G sub
    have aux_sym_1726 := h_step_43764 _ D _ (hT m)
    have aux_sym_9842 := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra aux_sym_8036
    have aux_sym_3199 := (G.f.fld_1557 _ _ _ D.θ D.𝒯 D.model).2 (aux_sym_10135 𝔲 D).1 F.aux_sym_4014 inferInstance
    have : D.aux_sym_7125 (T m) < D.aux_sym_7125 (p m) := ((G.f.fld_1254 _ _ _ (D.aux_sym_3806 G)).2.2.2.2 _ (aux_sym_3199 _ (hT m)).1).2 _ (aux_sym_3199 _ (hp m).1.1).1
      (sub.ssubset_of_ne aux_sym_8036)
    omega
  obtain ⟨⟨ξ, hξ⟩, aux_sym_9304⟩ := k.aux_sym_4465 _ 𝒥.k₀ 𝒰 x 𝒥.aux_sym_4293.1
  obtain ⟨aux_sym_10287, C, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, -, aux_sym_4986⟩ := aux_sym_2287 k (x := ξ) (fun P o h j =>
    ((aux_sym_7729.aux_sym_39 _ fun i => (aux_sym_7729.ev (o.aux_decl_121 i) fun _ => aux_sym_7729.aux_sym_353 _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [aux_sym_7729.aux_sym_353 _, aux_sym_7729.const (zero_mem _)])).aux_decl_25 hξ).2
      ((aux_sym_7356.and (((aux_sym_7729.ev o fun _ => aux_sym_7729.aux_sym_353 _).aux_decl_25 hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((aux_sym_7729.aux_sym_39 _ fun _ => (aux_sym_7729.aux_sym_353 _).mul (aux_sym_7729.aux_sym_353 _)).eq (aux_sym_7729.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (aux_sym_7356.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, aux_sym_6544, aux_sym_1186, ⟨T₀, aux_sym_6643, t0⟩, aux_sym_9878⟩ := h_step_31044 𝒥 h_step_6528 _ (fun i => ξ (inl (inl i))) aux_sym_10287 C c1 aux_sym_10146 (by omega)
    (fun P o hP j => by
      simp only [aux_sym_10046]
      refine ((aux_sym_7729.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact aux_sym_7729.aux_sym_353 _).aux_decl_25 hξ).2 (aux_sym_7356.mono fun m y => ?_)
      obtain ⟨Δ, aux_sym_2778, y2⟩ := y.aux_sym_5993 j
      simp only [y.val, y2]
      exact hP _ y.mem Δ aux_sym_2778) aux_sym_6327
  obtain ⟨aux_sym_9003, aux_sym_6212, -⟩ := 𝒥.op _ m1
  have h_step_37638 : AuxNs6773 F.aux_sym_4014 𝒰 (fun m => F.aux_sym_138 (co M) 𝒥.c₀ (T m)) (F.aux_sym_138 (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono h_step_35739)]
    exact eventually_congr (aux_sym_1878.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ aux_sym_9003 _ aux_sym_6212 h_step_37638
  have cS := AuxNs462.of_scheme_lem_475 G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.aux_sym_1043 _)
  obtain ⟨γ, hγ, 𝔟, aux_sym_4629, le, aux_sym_6480⟩ := aux_sym_9878 𝔮 (p 0) (hp 0).1 (aux_lem_18486 (of_complex_lem_416 (le_of_complex_lem_46 C)
    ((((aux_sym_10135 𝔲 D).2.1 F.aux_sym_4014).2.1 _).1 cS).1) (L1.aux_sym_208 cS (aux_sym_7356.mono fun m y => aux_mem_lem_2483 _ ((hp 0).1.aux_lem_26489.2 y.adm))))
  have h_step_29008 := aux_sym_9218 l hγ
  obtain ⟨-, t1, t2⟩ := aux_lem_4573 G l h_step_29008 aux_sym_4629
  obtain ⟨aux_sym_9222, -, aux_sym_8421, aux_sym_9739⟩ := t2 T₁ aux_sym_9003
  choose Δ h_step_29804 h_step_35891 using aux_sym_6544
  obtain ⟨Λ, l1, aux_sym_1247⟩ := linear_map_complex_eq_zero_of_finset_lem b.hB1 aux_sym_9404 aux_sym_9003 aux_sym_6212
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have aux_sym_3782 : aux_decl_215 g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, aux_sym_10896⟩ := aux_sym_7370 Y hY
    refine (l.fld_256 g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [aux_sym_10896]
    change linearMapComplexDef_49 g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have aux_sym_4960 : (aux_sym_161 g ((Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 (S i)))).IsSymm := by
      simpa using (aux_eq_lem_15862 l aux_sym_9003 (S := (Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub aux_sym_9003.1
    have := aux_sym_1247 _ ((aux_lem_24468 l n1 (h_step_29804 (Fin.natAdd z i))).sub aux_sym_4960) (by
      rw [map_sub, ← l1, ← l1, h_step_35891, sub_eq_zero]
      ext j
      rw [complex_lem_276 l b.hB1 aux_sym_9003 _ (D.symm _ (S1 i)), e1, aux_sym_10046]
      exact ((aux_sym_7729.aux_sym_353 _).eq ((aux_sym_7729.const (SubfieldClass.ratCast_mem _ _)).mul (aux_sym_7729.aux_sym_353 _)) hξ).2 (aux_sym_7356.mono fun m y => y.aux_sym_3150 i j))
    have e : linearMapComplexDef_49 g r (a i • aux_sym_267 (aux_sym_4062 (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • linearMapComplexDef_49 g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (h_step_29804 _)
  have aux_sym_7269 : z + Module.finrank ℚ 𝔲 ≤ aux_sym_5355 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, h_step_29804 j⟩ : aux_sym_5617 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (aux_sym_5617 𝔫 T₁).subtype) (by
        convert aux_sym_6327 using 1
        exact funext fun j => (l1 _).symm.trans (h_step_35891 j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have aux_sym_1197 : subfieldComplexDef_10 C (fun e : AuxNs119 (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    le_of_subfield_complex_lem_4 k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, aux_sym_378 ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (aux_sym_4544 _)) (sum_mem fun s _ => mul_mem (ht s) (hE (aux_sym_4544 _)))
      refine mem_of_matrix_det_lem_6 (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((aux_sym_7729.det (complex_of_subfield_lem_4 _ true)).aux_sym_82 hξ).2 (aux_sym_7356.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((aux_sym_7729.aux_sym_39 Finset.univ fun a => (aux_sym_7729.aux_sym_353 (inl (inl (inl (i, a))))).mul (complex_of_subfield_lem_4 _ true a j)).eq
        (complex_of_subfield_lem_4 _ false i j) hξ).2 (aux_sym_7356.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have aux_sym_9366 := pc γ hγ T₁ aux_sym_9003
  have aux_sym_3055 : aux_sym_47 γ.1 T₀ ∈ aux_sym_179 𝔟 (aux_sym_47 γ.1 T₁) := aux_sym_8421 ▸ Set.mem_image_of_mem _ aux_sym_6643
  have h_step_20771 : ∀ c i, co M (aux_sym_47 γ.1 T₀) i / co M (aux_sym_47 γ.1 T₀) c ∈ C := fun c i => by
    rw [eq_of_complex_lem_191 (pc γ hγ T₀ aux_sym_6643.1)]; exact t0 c i
  have L2 := L1.aux_sym_187 aux_sym_6480.1 (D.aux_lem_21341 G l hγ aux_sym_9003)
  have nb := aux_sym_9222 n1
  generalize aux_sym_47 γ.1 T₀ = T₂ at aux_sym_3055 h_step_20771
  generalize aux_sym_47 γ.1 T₁ = q at aux_sym_6480 aux_sym_9739 aux_sym_9366 aux_sym_3055 L2 nb
  have ub := t1 𝔲 aux_sym_3782
  have h_step_22965 := aux_sym_6480.aux_lem_23197 l nb
  refine ⟨𝔟, q, ub, le, h_step_22965, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact mem_of_complex_lem_189 _ _ (hp m).1.1,
    by rw [← y.1]; exact mem_of_complex_lem_189 _ _ (hT m)⟩), by omega, fun h_step_15204 aux_sym_2540 D₁ s => ?_⟩
  obtain ⟨q', aux_sym_7043, h_step_52310, alg⟩ : ∃ q' ∈ aux_sym_179 𝔟 q, aux_sym_7570 h_step_15204 q' ∧ subfieldComplexDef_11 ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, aux_sym_9368, -⟩ := s.ex q h_step_22965
    obtain ⟨⟨𝒵, -, aux_sym_7014⟩, aux_sym_619⟩ := b.fld_1274 g r M c 𝒯 hg aux_sym_2540 D₁
    obtain ⟨Z, -, aux_sym_5944⟩ := aux_sym_7014 q₀ aux_sym_9368.1
    obtain ⟨s1, -, -, Sf, -, aux_sym_4813⟩ := aux_sym_619 Z q₀ aux_sym_5944
    obtain ⟨aux_sym_2697, aux_sym_6329⟩ := aux_sym_4813.self_of_nhdsWithin aux_sym_9368.1
    have y : q₀ + aux_sym_161 g (Matrix.of (Sf q₀)) ∈ aux_sym_179 (aux_decl_215 g aux_sym_2540) q₀ := by
      rw [(((l.fld_1691 g r).2.2 _ aux_sym_9368.1).2.2.2.2.2 aux_sym_2540 D₁.symm).2.2.2]; exact ⟨_, aux_sym_2697, rfl⟩
    exact ⟨_, ((l.fld_256 g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ aux_subset_lem_45 (s.le.2.2.2.trans inf_le_right) _ y,
      aux_sym_9368.aux_lem_26489.1 (aux_subset_lem_45 (s.le.2.2.2.trans inf_le_left) _ y), (aux_sym_619 Z _ (s1 y)).2.2.1 aux_sym_6329⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ aux_sym_179 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ h_step_15204 aux_sym_2540 a q' s (h_step_22965.aux_lem_26489.1 (aux_subset_lem_45 s.le.1 _ ha))
      (((l.fld_256 g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ aux_sym_7043) h_step_52310).1 𝔲 D D₁ ub
    have aux_sym_9368 : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      mem_of_subfield_complex_lem_15 (aux_lem_18200 (le_of_subfield_complex_lem_2 (le_of_complex_lem_46 E) (mem_of_subfield_complex_lem_10 D h0 h)) (x1 i i'))
    exact ⟨aux_sym_9368, fun c i => mem_of_subfield_complex_lem_15 (aux_lem_18200 (le_of_subfield_complex_lem_2 bot_le aux_sym_9368) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ aux_sym_3055.1)
  obtain ⟨h_step_27588, h_step_54550⟩ := chain C c2 T₂ aux_sym_3055 c₂ h₂ (h_step_20771 c₂)
  have aux_sym_527 : aux_sym_5355 𝔟 q + D₁.aux_sym_7125 q' + z ≤ ω + D.aux_sym_7125 q := by
    have r1 := eq_of_subfield_complex_lem C aux_sym_9366
    have r2 := (((aux_sym_10135 𝔲 D).2.1 C).2.2 q aux_sym_6480.1).2.1
    have aux_sym_1252 := ((k.hRK _ _ (aux_sym_4696 F.aux_sym_4014 (D₁.θ q')) _ _ (D.aux_sym_82 aux_sym_6480.1) (D.aux_sym_82 aux_sym_6480.1)).2.2.2 C (le_of_subfield_complex_lem_2 (le_of_complex_lem_46 C) h_step_27588)).1
    obtain ⟨-, aux_sym_8663, aux_sym_1726, -⟩ := k.hRK _ _ F.aux_sym_4014 _ _ (D.aux_sym_82 aux_sym_6480.1) (D₁.aux_sym_82 h_step_52310.1)
    have aux_sym_9842 := aux_sym_1726.1 ((pr r _ _ h_step_15204 aux_sym_2540 q q' s h_step_22965 aux_sym_7043 h_step_52310).1 𝔲 D D₁ ub)
    have aux_sym_6830 := h_step_43764 _ D _ aux_sym_6480.1
    have aux_sym_10713 := h_step_43764 _ D₁ _ h_step_52310.1
    have h_step_47472 : aux_sym_5355 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + aux_sym_332 C (co M T₁) := aux_sym_1186.trans (Nat.add_le_add_right aux_sym_1197 _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' h_step_52310.1)
  obtain ⟨U, hU, u0⟩ := hm.aux_sym_4076 q' h_step_52310.1
  have q0 := aux_lem_28682 aux_sym_9366 aux_sym_6212
  have aux_sym_10624 : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (eq_of_complex_lem_191 aux_sym_9366 _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (aux_sym_9304 ξ hξ).2 _ (F.aux_sym_138 (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (aux_mem_lem_1481 _ aux_sym_6480.1) _ q0 fun i => by
        rw [aux_sym_10624]
        exact mem_algebraicClosure_iff.2 (aux_lem_4536 (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have aux_sym_4795 := ((k.aux_sym_4465 _ 𝒥.k₀ 𝒰 y 𝒥.aux_sym_4293.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', aux_sym_9440, aux_sym_10896⟩ := eventually_filter_exists_lem_3 (𝒰 := 𝒰) (P := fun a => a ∈ aux_sym_10858 g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.aux_sym_138 (co M) c₁ a = y m) (by
      filter_upwards [aux_sym_4795, ((aux_sym_7729.aux_sym_353 c₁).eq (aux_sym_7729.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((aux_sym_7729.aux_decl_100 U fun i => aux_sym_7729.aux_sym_353 i).aux_sym_82 (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 aux_sym_9368 aux_sym_9616
      exact ne_zero_of_mvpoly_complex_lem_4 hm hd aux_sym_9368 ⟨U, hU, aux_sym_9616⟩ fun e P aux_sym_2778 y2 h_step_28263 => x1 P (y2.mono h_step_35739) (by
        change eval (F.aux_sym_138 (co M) c₁ q') P = 0
        rw [aux_lem_31831, aux_lem_5346 aux_sym_2778, h_step_28263 _ h_step_52310.1, mul_zero]))
  have aux_sym_6390 := ((pl a'' aux_sym_9440).2 aux_sym_2540 D₁).1 q' h_step_52310.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono h_step_35739)).trans (eventually_congr (aux_sym_10896.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, aux_sym_4884, aux_sym_6486⟩ := pr r _ _ h_step_15204 aux_sym_2540 q q' s h_step_22965 aux_sym_7043 h_step_52310
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := aux_sym_4884 P hP
      refine ((aux_sym_7729.ev (Over.mono o h_step_35739) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (aux_sym_7729.aux_sym_353 _).mul (aux_sym_7729.aux_sym_353 _)).aux_decl_25 hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← aux_sym_10624, F.aux_sym_138]
      rw [eval_eq_of_mvpoly_complex_lem_21 he, (aux_sym_6486 q aux_sym_6480.1 q' h_step_52310.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [aux_sym_324], by rwa [aux_sym_324],
        by rwa [aux_sym_324, aux_sym_324]⟩ P hP, mul_zero]
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun i => mvpoly_complex_ne_zero_of_subfield_lem k.fld_2307 (K := F.aux_sym_4014) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.aux_sym_138 (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (aux_mem_lem_1481 _ aux_sym_6480.1) _ q0 fun i => (aux_sym_10624 i).symm ▸ hx i).2 c₁ i
  have aux_sym_9551 : ∀ i {P : MvPolynomial (Option (aux_sym_3063 g r M)) ℂ}, Over F.aux_sym_4014 P → aux_sym_7729 𝒥.k₀
      fun v : aux_sym_6058 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ aux_sym_3063 g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    aux_sym_7729.ev (o.mono h_step_35739) fun o => by cases o <;> exact aux_sym_7729.aux_sym_353 _
  have h_step_37182 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.aux_sym_4014 := by
    filter_upwards [aux_sym_7356, aux_sym_1878, lc, aux_sym_10896, eventually_all.2 fun i => ((aux_sym_9551 i (aux_sym_1323 i)).aux_decl_25 hy).1 (aux_sym_1492 i),
      eventually_all.2 fun i => ((aux_sym_9551 i ((aux_sym_1323 i).aux_decl_121 none)).aux_sym_82 hy).1 (aux_sym_4257 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((aux_sym_7729.aux_sym_39 Finset.univ fun a => (aux_sym_9551 i ((aux_sym_1323 i).aux_decl_121 (some a))).mul
        (aux_sym_7729.aux_sym_353 (inl (inr (inl (j, inr (inl a))))))).aux_decl_25 hy).1 (by
          have := aux_sym_4986 _ _ (aux_sym_1323 i) (aux_sym_1492 i) j
          rwa [show aux_sym_10287 j (F.aux_sym_138 (co M) c₁ q' i) = 0 from (c1 _).1 (h_step_54550 c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 aux_sym_9368 aux_sym_9616 aux_sym_647
    obtain ⟨aux_sym_9049, aux_sym_1951, d1, d2, -, -, -, -, h_step_52562, h_step_35166⟩ := aux_sym_2287 k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have aux_sym_2778 : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have aux_sym_3129 : y m ≠ 0 := fun e => one_ne_zero (aux_sym_2778.symm.trans (congrFun e c₁))
    have aux_sym_5144 : ∀ i, y m i ∈ aux_sym_1951 := fun i => (d1 _).2 fun j => by
      have := h_step_35166 (y m i) _ (aux_sym_1323 i) (aux_sym_9368 i) j
      have aux_sym_9215 := aux_sym_647 i j
      simp only [Sum.elim_inl, Sum.elim_inr] at aux_sym_9215
      rw [aux_sym_9215, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (aux_sym_9616 i)
    have aux_sym_7712 : ∀ i, IsAlgebraic (aux_sym_4696 F.aux_sym_4014 (co M (T m))) (y m i) := fun i =>
      of_mvpoly_subfield_lem_5 k.fld_2307 (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact aux_mem_lem_1669 _ _ _ _) ((aux_sym_1323 i).mono le_sup_left) (aux_sym_9368 i) (aux_sym_9616 i)
    obtain ⟨-, aux_sym_8663, aux_sym_1726, -⟩ := k.hRK _ _ F.aux_sym_4014 _ _ (hm.ne _ (hT m)) aux_sym_3129
    have aux_sym_9842 := aux_sym_1726.1 fun c i => by rw [div_eq_mul_inv]; exact (aux_sym_7712 i).mul (aux_sym_7712 c).inv
    rw [e] at h_step_52562
    have r1 := h_step_52562.trans (le_of_subfield_complex_lem_7 k.hRK aux_sym_1951 n0)
    have r2 := ((k.hRK _ _ (aux_sym_4696 F.aux_sym_4014 (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 aux_sym_1951
      (le_of_subfield_complex_lem_2 (le_of_complex_lem_46 aux_sym_1951) fun c i => div_mem (aux_sym_5144 i) (aux_sym_5144 c))).1
    have aux_sym_1252 := x0.2
    intro i
    simpa [aux_sym_2778] using (iff_of_subfield_complex_lem_3 (K := F.aux_sym_4014) k.hRK aux_sym_3129).1 (by omega) c₁ i
  have aux_sym_8639 : ∀ T', aux_sym_7570 h_step_15204 T' → aux_sym_5787 𝔟 T' := fun T' h =>
    (((l.fld_1691 g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.aux_le_lem_7911 l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := eventually_filter_exists_lem_3 (𝒰 := 𝒰) (α := aux_sym_3628 (g + r) × aux_sym_3628 (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.aux_decl_367 F.aux_sym_4014 A.2 = D₁.aux_decl_367 F.aux_sym_4014 (a'' m) ∧ D.aux_decl_367 F.aux_sym_4014 A.1 = D.aux_decl_367 F.aux_sym_4014 (p m) ∧ A.2 ∈ aux_sym_179 𝔟 A.1 ∧
      aux_sym_5787 𝔟 A.1 ∧ aux_sym_7570 h_step_15204 A.2 ∧ D₁.aux_sym_7125 A.2 = 0 ∧ aux_sym_5355 𝔟 q + D₁.aux_sym_7125 q' + z ≤ aux_sym_5355 (𝔟 ⊓ aux_sym_2974 𝔲 A.1) A.1 + D.aux_sym_7125 q) (by
      filter_upwards [aux_sym_7356, aux_sym_1878, lc, aux_sym_10896, rel, h_step_37182] with m h e x0 x1 aux_sym_9368 aux_sym_9616
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨aux_sym_2778, y2, h_step_28263⟩, rfl⟩, ⟨a, aux_sym_9215, h_step_20990⟩, h_step_31393⟩ := h.min
        ((fun d : aux_sym_5458 (g + r) × aux_sym_5458 (g + r) => aux_sym_47 d.1.1 '' aux_sym_179 𝔟 (aux_sym_47 d.2.1 (a'' m))) ''
          {d | d.1 ∈ aux_sym_5353 g r M ∧ d.2 ∈ aux_sym_5353 g r M ∧ aux_sym_7570 h_step_15204 (aux_sym_47 d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨aux_sym_2778, -, h_step_28263⟩, rfl⟩
          obtain ⟨𝔩, h_step_15950⟩ := aux_exists_lem_379 G d.1 𝔟
          obtain ⟨aux_sym_7014, -, aux_sym_619, -⟩ := (aux_lem_4573 G l (aux_sym_9218 l aux_sym_2778) h_step_15950).2.2 _ h_step_28263.1
          exact ⟨𝔩, _, aux_sym_7014 (aux_sym_8639 _ h_step_28263), aux_sym_619⟩) fun T' hT' n' hf => by
          obtain ⟨δ, aux_sym_2778, δ', y2, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := (aux_sym_6486 T' hT' _ (aux_sym_9440 m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := aux_sym_4884 P hP
            have := hf _ (aux_sym_7729.ev (Over.mono o h_step_35739) (e := fun v e => v e.1 * y m e.2)
              fun e => (aux_sym_7729.aux_sym_353 _).mul (aux_sym_7729.const (h_step_35739 (aux_sym_9616 _)))) (by rw [← e]; exact aux_sym_9368 P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((eval_eq_of_mvpoly_complex_lem_21 hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem aux_sym_2778, y2, aux_sym_619⟩, rfl⟩, aux_sym_47 δ.1 T', ⟨aux_sym_7014.1, ?_⟩, aux_sym_3653 G l (aux_sym_9218 l aux_sym_2778) hT'⟩
          simpa using neg_mem aux_sym_2634.2
      simp only at aux_sym_2778 y2 h_step_28263 aux_sym_9215 h_step_20990 h_step_31393
      obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := (l.fld_256 g r 𝔟 _ (aux_sym_8639 _ h_step_28263)).2.1 a aux_sym_9215
      obtain ⟨𝔩, h_step_15950⟩ := aux_exists_lem_379 G δ 𝔟
      obtain ⟨aux_sym_2634, -, aux_sym_6603, -⟩ := (aux_lem_4573 G l (aux_sym_9218 l aux_sym_2778) h_step_15950).2.2 _ aux_sym_9215.1
      have h_step_14060 := ((aux_lem_4573 G l (aux_sym_9218 l aux_sym_2778) (aux_lem_22885 h_step_15950 (aux_lem_30314 G l (aux_sym_9218 l aux_sym_2778) 𝔲 aux_sym_9215.1))).2.2 _ aux_sym_9215.1).2.2.2
      rw [h_step_20990] at aux_sym_2634 aux_sym_6603 h_step_14060
      have h_step_36088 := h_step_31393 𝔩 (aux_sym_2634 aux_sym_7014) (by rw [← aux_sym_619, aux_sym_6603])
      have h_step_43116 : D₁.aux_decl_367 F.aux_sym_4014 (aux_sym_47 δ'.1 (a'' m)) = D₁.aux_decl_367 F.aux_sym_4014 (a'' m) := eq_of_complex_lem_786 _ (D₁.aux_lem_21341 G l y2 (aux_sym_9440 m))
      have h_step_38197 : D.aux_decl_367 F.aux_sym_4014 (T m) = D.aux_decl_367 F.aux_sym_4014 a := by rw [← h_step_20990]; exact eq_of_complex_lem_786 _ (D.aux_lem_21341 G l aux_sym_2778 aux_sym_9215.1)
      have h_step_28937 : D₁.aux_sym_7125 (a'' m) = 0 := by
        rw [h_step_43764 _ D₁ _ (aux_sym_9440 m)]
        exact (iff_of_subfield_complex_lem_3 k.hRK (D₁.aux_sym_82 (aux_sym_9440 m))).2 (mem_of_subfield_complex_lem_10 D₁ x1.1 fun i => by
          have := aux_sym_9616 i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, aux_sym_47 δ'.1 (a'' m)), trivial, h_step_43116, h_step_38197.symm.trans x0.1, aux_sym_619.symm ▸ aux_mem_lem_1481 _ h_step_28263.1, aux_sym_7014, h_step_28263, ?_, ?_⟩
      · rw [← h_step_28937]; unfold AuxNs462.aux_sym_7125; simp only [h_step_43116]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', aux_sym_7043, h_step_52310, aux_sym_6390.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact mem_of_complex_lem_189 _ _ y.2.2.2.2.1.1, by rw [y.1]; exact mem_of_complex_lem_189 _ _ (aux_sym_9440 m)⟩), hA.mono fun m y => y.2⟩
end aux_sym_2832
