import Proofs.ArtinGalois.ArtinGaloisNs50MatrixLinear288

namespace CoreArithmeticNs2522.ArtinGaloisNs50

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 LinearRecurrenceNs142.ArtinGaloisNs1542 IntermediateField

abbrev SearchProcedure : Type := (ℕ × ℕ) × (List ℕ × List (List AlgebraicNumbers) × List AlgebraicNumbers) × List (List AlgebraicNumbers) × List AlgebraicNumbers × List (List AlgebraicNumbers)

noncomputable def artinGaloisDef_20 (g : ℕ) (x : SearchProcedure) : ArtinGaloisNs2698 g x.1.1 x.1.2 :=
  matrixLinearDef_288 g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def artinGaloisDef_1072 (g k m j T d : ℕ) (S : List AlgebraicNumbers) : List SearchProcedure := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  IsLinearRecurrenceIffPred (IsLinearRecurrenceIffPred S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ IsLinearRecurrenceIffPred S (8 ^ g * 8 ^ g)) ×ˢ
    IsLinearRecurrenceIffPred (IsLinearRecurrenceIffPred S T) m ×ˢ IsLinearRecurrenceIffPred S m ×ˢ IsLinearRecurrenceIffPred (IsLinearRecurrenceIffPred S (m ^ d)) j

noncomputable def sum_eq_lem_2612 (d m : ℕ) (Q : List AlgebraicNumbers) : List (AlgebraicNumbers × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (IsCombinatoricsGraphIffPred m c))

theorem polynomialRingsDef_824 {g n : ℕ} {x : SearchProcedure} {K : AlgClosureLoc10} (l : x.2.2.2.1.length = x.1.2) (v : (artinGaloisDef_20 g x).CoreArithmeticModelNs K n)
    (A : SchemesCurvesNs602 K) (h : (artinGaloisDef_20 g x).ArtinGaloisNs138 A) :
    CoreArithmeticNs3336 (x.2.2.2.1, x.2.2.2.2.map (sum_eq_lem_2612 (wittSubspaceDef_174 g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.nat_deg_ne_zero_of_coeff_lem.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((linear_recurrence_iff_lem_36 finFunctionFinEquiv).1 (List.forall_mem_map.1 v.nat_deg_ne_zero_of_coeff_lem.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → AlgebraicNumbers), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → AlgebraicNumbers), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [sum_eq_lem_2612, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [linear_recurrence_eq_lem_64]
    simp [core_arithmetic_eq_lem_110]

theorem core_arithmetic_iff_lem_4 {g k m n : ℕ} {K : AlgClosureLoc10} {c : ArtinGaloisNs2698 g k m} (v : c.CoreArithmeticModelNs K n) {S : List AlgebraicNumbers}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.forms, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ artinGaloisDef_1072 g k m c.forms.length ((16 * k * artinGaloisDef_112 g k) ^ g * (16 * k * artinGaloisDef_112 g k) ^ g)
      (wittSubspaceDef_174 g (16 * k)) S ∧ artinGaloisDef_20 g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → AlgebraicNumbers} (o : ∀ b, w b ∈ S) : ∃ u ∈ IsLinearRecurrenceIffPred S t, core_arithmetic_eq_lem_110 e u = w :=
    ArtinGaloisStruct498 e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * artinGaloisDef_112 g k) := ⟨by simp [artinGaloisDef_112, wittSubspaceDef_174, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := ArtinGaloisStruct498 (linearRecurrenceDef_2 _ _) [] fun l => r (linearRecurrenceDef_2 _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (linearRecurrenceDef_2 g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [PolynomialRingsNs1402.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := ArtinGaloisStruct498 (.refl _) [] fun i => r (linearRecurrenceDef_2 _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.forms) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (linearRecurrenceDef_2 g k a : ℕ) = x, W, ν), V, O,
    c.forms.map f), ?_, ?_⟩
  · simp only [artinGaloisDef_1072, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact linear_recurrence_iff_lem_106.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [artinGaloisDef_20, matrixLinearDef_288, ArtinGaloisNs2698.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem computable_eq_lem_1038 {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  computable_eq_lem_28 h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable AlgebraicNumbers] {g k m j T d : α → ℕ}

theorem computable_eq_lem_96 {S : α → List AlgebraicNumbers} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => artinGaloisDef_1072 (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (computable_eq_lem_1038 (computable_eq_lem_6 (const []) (mvpoly_poly_eq_lem_28 hk hm)) (computable_eq_lem_1038 (computable_eq_lem_1038
    (computable_eq_lem_1342 (computable_eq_lem_194 hg hk)) (computable_eq_lem_1038 (computable_eq_lem_944 (computable_eq_lem_944 hS (mul N N)) hT)
      (computable_eq_lem_944 hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (computable_eq_lem_1038
        (computable_eq_lem_944 (computable_eq_lem_944 hS hT) hm) (computable_eq_lem_1038 (computable_eq_lem_944 hS hm)
          (computable_eq_lem_944 (computable_eq_lem_944 hS (pow hm hd)) hj))))).of_eq fun _ => (artinGaloisDef_1072.eq_1 ..).symm

theorem computable_eq_lem_1338 {F : α → List (List AlgebraicNumbers)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (sum_eq_lem_2612 (d a) (m a)) := by
  have := pow hm hd
  unfold sum_eq_lem_2612
  refine map hF (map (computable_eq_lem_14 (this.comp .fst)) ?_)
  fun_prop

end ArtinGaloisNs50

open ArtinGaloisNs50 SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

theorem artin_galois_eq_lem_426 (h : ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 → ComputableStruct4) : IsComputableExistsPred224 := by
  intro _ c
  classical
  have : ComputableTypeclass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.computable_iff_lem_14
  have π : Computable fun x : ((AlgebraicNumbers × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computable_eq_lem_10 (snd .fst)
  have T := pow (mul (mul (const 16) (computable_eq_lem_10 .snd)) (computable_eq_lem_666 π (computable_eq_lem_10 .snd))) π
  have H := computable_eq_lem_14 (add (snd (Computable.snd (α := AlgebraicNumbers × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_eq_lem_644 (computable_eq_lem_1038 H (computable_eq_lem_1038 H H)) (computable_eq_lem_96 π
    (computable_eq_lem_10 .snd) (computable_eq_lem_10 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_eq_lem_946 π (computable_eq_lem_10 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((AlgebraicNumbers × ℕ) × ℕ × ℕ) × SearchProcedure => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((AlgebraicNumbers × ℕ) × ℕ × ℕ) × SearchProcedure => (artinGaloisDef_20 x.1.2.1 x.2).CoreArithmeticModelNs ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    computable_eq_lem_408 (h c) (computable_eq_lem_10 (snd .fst)) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .fst)) (computable_eq_lem_10 (computable_eq_lem_10 x))
      (computable_eq_lem_10 (snd (computable_eq_lem_10 x))) (computable_eq_lem_10 (snd x)) (snd (snd (snd x))) (snd (snd (computable_eq_lem_10 x))) (computable_eq_lem_10 (snd (snd x))) (computable_eq_lem_10 (computable_eq_lem_10 .fst))
  refine ⟨_, computable_eq_lem_996 (computable_eq_lem_272 L (computable_eq_lem_1214 v (computable_eq_lem_590 (computable_eq_lem_26 (computable_eq_lem_10 (snd (snd x)))) (snd (computable_eq_lem_10 .snd)))))
    (mvpoly_poly_eq_lem_28 (computable_eq_lem_10 (snd (snd x))) (computable_eq_lem_1338 (computable_eq_lem_946 (computable_eq_lem_10 (snd .fst))
      (computable_eq_lem_10 (computable_eq_lem_10 .snd))) (snd (computable_eq_lem_10 .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, polynomialRingsDef_824 l v⟩
  · obtain ⟨y, p, rfl⟩ := core_arithmetic_iff_lem_4 v fun z q => (s H z).2 (o.2 z q)
    have l := (LinearRecurrenceNs142.ArtinGaloisNs1542.linear_recurrence_iff_lem_106.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      polynomialRingsDef_824 l v⟩

end CoreArithmeticNs2522
