import Proofs.NumberField.NumberFieldDerivationMvpoly68

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9640
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : aux_sym_360 p} {H : aux_sym_7836.AuxNs4060 s.N l}
variable (A : W.AuxNs5052 H N)
include A
theorem iff_of_ring_hom_lem_7 (aux_sym_3403 : matrixRingHomDef_5) {R : Type} [CommRing R] (φ : W.S j →+* R) : aux_sym_10607 (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((aux_sym_3403 _ _ _ (A.aux_sym_4369 j).1).2.2.2.1 R φ).1
theorem aux_lem_5775 {γ : aux_sym_5527 D.n} (m : γ ∈ D.aux_sym_5807 3) : ∃ y y' u, C.AuxNs1714 (.refl ℂ) y y' u ∧ W.AuxStruct247 (.refl ℂ) u (W.π (aux_sym_3395 γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (complex_lem_128 (inv_mem m) k)
  refine ⟨_, _, _, complex_lem_128 (inv_mem m) k, ?_⟩
  rwa [show (W.π (aux_sym_3395 γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.aux_sym_5190 a
    have := (t.lv M L a).2 h _ _ _ z (complex_lem_128 (inv_mem m) (aux_sym_9938 m e.1)) aux_sym_6933 ((A.aux_iff_lem_818 m e.1).1 e)
    rwa [← aux_sym_10662, inv_mul_cancel, aux_sym_324] at this]
theorem aux_lem_6250 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_1508 : auxDef_13631) (k : aux_sym_10430 D D d α) (h : aux_sym_8737 W j j' α S) (r : W.aux_decl_14 V M j S) : (inclusion h.1).Etale := by
  have aux_sym_5370 := (iff_of_ring_hom_lem_7 A aux_sym_3403 _).2 r.aux_sym_4369
  obtain ⟨⟨e, du⟩, q⟩ := aux_sym_1508 _ _ _ aux_sym_5370
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.aux_sym_4369 j).2.2.2.1 b _).symm, ((A.aux_sym_4369 j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := aux_eq_lem_9693 (A.aux_sym_4369 j').2.1 (A.aux_sym_4369 j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : aux_sym_5046 s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact of_ring_hom_lem_145 (φ := φ) (fun _ => rfl) _ ((iff_of_ring_hom_lem_7 A aux_sym_3403 φ).1 (((aux_sym_3403 _ _ _ aux_sym_5370).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem aux_le_lem_6336 (aux_sym_3403 : matrixRingHomDef_5) (r : W.aux_decl_14 V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := aux_sym_3403 _ _ _ (A.aux_sym_4369 j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (aux_sym (W.S j') _), .of_equiv (aux_sym (W.S j') _),
    of_ring_hom_lem_145 (φ := (aux_sym S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (of_ring_hom_lem_235 r.aux_sym_4369 (.of_bijective (aux_sym S' _).bijective))⟩
variable (P : W.AuxNs635 N v)
include P
theorem aux_lem_16325 (r : W.aux_decl_14 v.V M j S) (h : AuxNs399 v.V σ) (k : C.AuxNs1714 σ y y' u) (t : W.AuxStruct247 σ u Ψ) : W.aux_decl_14 v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := aux_lem_32682 A (aux_lem_18661 A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : aux_sym_2745 W.F v.V.toSubring = (aux_sym_2745 W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (aux_sym_2834 t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (aux_sym_2834 t h a m).1)
  obtain ⟨L, SL, g, aux_sym_8722, aux_sym_6713, gi, aux_sym_10007⟩ := r.aux_sym_10587
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.auxDef_241 (S.map Ψ.toRingHom) τ → W.auxDef_241 S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (aux_sym_273 σ c) ⟨_, m, t.cs c _ rfl⟩)
  have aux_sym_2321 : S.map Ψ.toRingHom ≤ W.AuxNs34 M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, aux_sym_2321, Ψ g, (lv g).2 aux_sym_8722, (map_ne_zero Ψ).2 aux_sym_6713, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (aux_sym S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact of_ring_hom_lem_235 r.aux_sym_4369 (.of_bijective (aux_sym S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), aux_decl_445 Ψ.symm.toRingHom (fun a n => (aux_sym_2834 t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact mem_of_ring_hom_lem_18 Ψ.toRingHom (fun a m => aux_le_lem_7668 ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := aux_sym_10007 a m
    exact ⟨n, by simpa using aux_decl_445 Ψ.toRingHom (fun a n => (aux_sym_2834 t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, aux_sym_5336, c1⟩ := (r.aux_sym_6944 _).1 (fs τ f)
    obtain ⟨x₁, u₁, aux_sym_5555, c2⟩ := aux_exists_lem_121 k L.1 L.2 (C.wf _ _ _ _ aux_sym_5336).1
    obtain ⟨x₂, aux_sym_2424, aux_sym_3657, aux_sym_10146⟩ := aux_exists_lem_121 k L.1 L.2 (C.wf _ _ _ _ aux_sym_5336).2.1
    obtain ⟨u', aux_sym_9236, -, aux_sym_10046⟩ := aux_lem_4047 aux_sym_5555 L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ aux_sym_9236 aux_sym_5336) aux_sym_3657
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, aux_lem_30736 (aux_lem_7282 (aux_lem_30736 aux_sym_10146 (aux_lem_4726 c2)) (aux_lem_7282 c1 aux_sym_6933)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have aux_sym_4629 := (r.aux_sym_6944 _).2 (f.imp (fs τ) fun e => aux_lem_4443 (aux_lem_4443 h e) (aux_lem_8485 h)) a m
    refine aux_lem_8405 A (aux_lem_18128 A P le f) L ((lv a).2 (SL m)) (aux_iff_lem_1878.2 fun Θ z z' w aux_sym_5336 c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.AuxNs34 M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, aux_sym_5555, c2⟩ := aux_exists_lem_121 k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, aux_sym_3657, aux_sym_10146⟩ := aux_exists_lem_121 aux_sym_5336 L.1 L.2 (C.wf _ _ _ _ aux_sym_5555).2.1
    obtain ⟨u', aux_sym_9236, aux_sym_10046, -⟩ := aux_lem_4047 k L.1
    obtain ⟨x₃, aux_sym_2424, aux_sym_4183, aux_sym_4544⟩ := aux_exists_lem_121 aux_sym_9236 L.1 L.2 (C.wf _ _ _ _ aux_sym_3657).2.1
    obtain ⟨u₃, aux_sym_7150, aux_sym_6327, -⟩ := aux_lem_4047 aux_sym_4183 L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ aux_sym_3657 aux_sym_10146 ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ aux_sym_5555 c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ aux_sym_7150 (aux_lem_4929 aux_sym_6327 (aux_lem_30736 (aux_lem_7282 aux_sym_4544 aux_sym_6933) aux_sym_10046)) (aux_sym_4629 _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ aux_sym_5555 aux_sym_3657) aux_sym_4183) (aux_lem_30736 (aux_lem_7282 aux_sym_4544 (aux_lem_7282 (aux_lem_30736 aux_sym_10146 c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.aux_lem_361 f1
theorem aux_lem_24676 (r : W.aux_decl_14 v.V M j S) {γ : aux_sym_5527 D.n} (m : γ ∈ D.aux_sym_5807 3) : W.aux_decl_14 v.V M j (W.pS (aux_sym_3395 γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := aux_lem_5775 A m; aux_lem_16325 A P r (fun _ _ => Iff.rfl) k t
theorem aux_lem_32897 (r : W.aux_decl_14 v.V M j S) (j') : W.aux_decl_14 v.V M j (S ⊔ W.S j') := A.aux_eq_lem_14319 r.le j' ▸ aux_lem_20119 A P r _ (A.aux_ne_zero_lem_551 aux_lem_5485 (A.aux_sym_1398 j))
theorem aux_lem_19681 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_1508 : auxDef_13631) (glue : auxDef_9209) (aux_sym_8472 : auxDef_5913) (k : aux_sym_10430 D D d α) (h : aux_sym_8737 W j j' α S) (r : W.aux_decl_14 v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.aux_decl_14 v.V M' j' S') : W.aux_decl_14 v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, aux_sym_6544, aux_sym_1186⟩ := aux_le_lem_6336 (α := α) A aux_sym_3403 r'
  obtain ⟨L, SL, g, aux_sym_8722, aux_sym_6713, gi, aux_sym_10007⟩ := r'.aux_sym_10587
  have lv : ∀ {a}, a ∈ W.AuxNs34 M' → W.π α a ∈ W.AuxNs34 M := fun m => aux_le_lem_1040 e (A.aux_mem_lem_1327 k m)
  have aux_sym_10120 : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.aux_sym_5530 (T ⊔ aux_sym_2745 W.F v.V.toSubring) → W.π α a ∈ W.aux_sym_5530 (U ⊔ aux_sym_2745 W.F v.V.toSubring) :=
    fun {T U _} q => mem_of_ring_hom_lem_18 (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.aux_sym_5530 _).comap _)
      (fun a m => aux_le_lem_7668 (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (aux_le_lem_7038 fun c m => Subring.mem_comap.2 (aux_le_lem_7668 (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ aux_sym_3826 m : W.π α _ ∈ _)))))
  have aux_sym_7426 : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F v.V.toSubring) := fun a m =>
    (aux_sym_10007 a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact aux_sym_10120 h.1 (aux_le_lem_8333 A.aux_le_lem_1309 f)
  have g1 := (map_ne_zero (W.π α)).2 aux_sym_6713
  refine aux_lem_23343 A P r le_sup_left (glue _ _ _ _ h.1 le n1 aux_sym_6544 (aux_lem_6250 A aux_sym_3403 aux_sym_1508 k h r) aux_sym_1186).1 (aux_lem_3903 r.aux_sym_10587 le_sup_left
    (sup_le r.aux_sym_10587.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv aux_sym_8722) g1 ?_ (map_inv₀ (W.π α) g ▸ aux_sym_10120 le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans aux_le_lem_7668).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := aux_sym_7426 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact aux_iff_lem_2097.2 (.of_pow n.succ_pos (aux_iff_lem_2097.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := aux_sym_7426 a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine aux_lem_2419 A r.aux_sym_10587.1 (lv (SL m)) fun y y' u z aux_sym_5336 c ev => ?_
    obtain ⟨u', aux_sym_5555, -, c'⟩ := aux_lem_7212 aux_sym_8472 k aux_sym_5336 e L r.aux_sym_10587.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ aux_sym_5336).2.1 a _).2 ((r'.aux_sym_6944 σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ aux_sym_5555 c' ((A.pull d α k y ev.1 a z).1 ev))
theorem le_of_prime_coprime_lem_2 [Fact p.Prime] (aux_sym_8472 : auxDef_5913) (reg : auxDef_9754) (aux_sym_868 : complexDef_492) (aux_sym_5807 : AuxNs4880) (k : aux_sym_10430 D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.aux_decl_14 v.V M j S ∧ aux_sym_8737 W j j' α S ∧ S ≤ W.aux_sym_5530 (W.S j ⊔ W.pS α (W.S j') ⊔ aux_sym_2745 W.F v.V.toSubring) := by
  classical
  have L : AuxNs1460 M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_9620⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, AuxNs399 v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ aux_sym_7723 W M σ) ∧ ∀ a b, W.c j j' α a b ∈ aux_sym_7723 W M σ := fun σ h =>
    ⟨fun l => aux_iff_lem_1878.2 fun Ψ y y' u aux_sym_5336 c1 t => let ⟨_, aux_sym_5555, c2, _⟩ := aux_lem_7212 aux_sym_8472 k aux_sym_5336 e aux_lem_7786 L.1 c1; t.hk d α α _ _ _ k k aux_sym_5555 c2 _ l,
    fun a b => aux_lem_2419 A L (aux_le_lem_1040 e (aux_sym_1323 a b).2.1) fun y y' u z aux_sym_5336 c1 => let ⟨_, aux_sym_5555, c2, _⟩ := aux_lem_7212 aux_sym_8472 k aux_sym_5336 e aux_lem_7786 L.1 c1
      (aux_sym_868 D C s K W l H N A j j' σ d α α y y' u _ (aux_lem_18661 A P h) k aux_sym_5336 aux_sym_5555 c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have aux_sym_9032 : ∀ σ, AuxNs399 v.V σ → ∀ t, x t ∈ aux_sym_7723 W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine aux_iff_lem_1878.2 fun Ψ y y' u aux_sym_5336 c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => aux_iff_lem_1878.1 ((w σ h).2 a b) Ψ y y' u aux_sym_5336 c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => aux_sym_9620 (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(aux_sym_1323 a b).2, (aux_sym_1323 a b).1])
  have aux_sym_4553 : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.AuxNs34 M := sup_le (A.aux_le_lem_10060 L.2) inf_le_left
  have aux_sym_1403 : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (aux_le_lem_1040 e)) _
  obtain ⟨S, r, le, E⟩ := aux_sym_5807 D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := aux_sym_1403 (le_sup_right (a := W.S j) ⟨A.aux_mem_lem_792 k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => aux_lem_8405 A (aux_lem_18661 A P h) L (aux_sym_4553 this) ((w σ h).1 l)⟩
      · exact ⟨aux_sym_1403 (hn t), fun σ h => aux_lem_8405 A (aux_lem_18661 A P h) L (aux_sym_4553 (aux_sym_1403 (hn t))) (mul_mem (pow_mem (aux_lem_80 (fun a => aux_iff_lem_1878.2
          fun _ _ _ _ _ _ t => aux_eq_lem_5714 A (aux_lem_18661 A P h) t a) (w σ h).1 _) _) (aux_sym_9032 σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := aux_lem_80 (fun a => r.le (A.aux_mem_lem_64 a)) (fun l => E' (.inl l)) _
  exact ⟨_, aux_lem_20119 A P r m aux_sym_1492, ⟨A.aux_le_lem_2897 k (A.aux_sym_1398 j) (fun a => aux_le_lem_1737 m (r.le (A.aux_mem_lem_64 a))) (aux_le_lem_1737 m (r.le (A.aux_sym_9409.1 le_rfl).2.1))
    (fun l => aux_le_lem_1737 m (E' (.inl l))) (aux_mem_lem_368 m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    aux_le_lem_1628 m aux_sym_1492 (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans aux_le_lem_7668)
      (inf_le_right.trans (aux_le_lem_8333 (A.aux_le_lem_1309.trans (sup_le_sup_right le_sup_left _)))))) aux_sym_4257.2⟩
omit A P in
theorem aux_sym_4832 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_1508 : auxDef_13631) (glue : auxDef_9209) (aux_sym_8472 : auxDef_5913) (reg : auxDef_9754) (aux_sym_868 : complexDef_492) (aux_sym_5807 : AuxNs4880) : coprimeDef_2 :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨aux_lem_18356 A P, fun _ _ r => ⟨aux_lem_32897 A P r, fun _ => aux_lem_24676 A P r, fun _ _ _ _ _ => aux_lem_16325 A P r⟩,
    fun _ _ _ _ k c => ⟨le_of_prime_coprime_lem_2 A P aux_sym_8472 reg aux_sym_868 aux_sym_5807 k c, fun _ h r => ⟨aux_lem_6250 A aux_sym_3403 aux_sym_1508 k h r, fun _ _ => aux_lem_19681 A P aux_sym_3403 aux_sym_1508 glue aux_sym_8472 k h r⟩⟩⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9640
